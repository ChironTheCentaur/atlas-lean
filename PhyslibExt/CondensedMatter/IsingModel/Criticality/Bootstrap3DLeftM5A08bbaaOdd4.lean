/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbaaCore

/-!
# Mixed Odd Chunk 4 for `[0.509,0.50975]x[1.2375,1.23875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..17]` for `m5a_08bbaa` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_08bbaa_od6_0 :
    m5a_08bbaa_odBoxOk 6
      ⟨56, 57, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_1 :
    m5a_08bbaa_odBoxOk 6
      ⟨114, 115, 16, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_2 :
    m5a_08bbaa_odBoxOk 6
      ⟨115, 116, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_3 :
    m5a_08bbaa_odBoxOk 6
      ⟨116, 117, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_4 :
    m5a_08bbaa_odBoxOk 6
      ⟨117, 118, 16, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_5 :
    m5a_08bbaa_odBoxOk 6
      ⟨118, 119, 16, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_6 :
    m5a_08bbaa_odBoxOk 6
      ⟨119, 120, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_7 :
    m5a_08bbaa_odBoxOk 6
      ⟨120, 121, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_8 :
    m5a_08bbaa_odBoxOk 6
      ⟨121, 122, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_9 :
    m5a_08bbaa_odBoxOk 6
      ⟨61, 62, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_10 :
    m5a_08bbaa_odBoxOk 6
      ⟨62, 63, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_11 :
    m5a_08bbaa_odBoxOk 6
      ⟨63, 64, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_12 :
    m5a_08bbaa_odBoxOk 6
      ⟨32, 33, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_13 :
    m5a_08bbaa_odBoxOk 6
      ⟨33, 34, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_14 :
    m5a_08bbaa_odBoxOk 6
      ⟨34, 35, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_15 :
    m5a_08bbaa_odBoxOk 6
      ⟨35, 36, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_16 :
    m5a_08bbaa_odBoxOk 6
      ⟨36, 37, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_17 :
    m5a_08bbaa_odBoxOk 6
      ⟨37, 39, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_18 :
    m5a_08bbaa_odBoxOk 6
      ⟨39, 41, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_19 :
    m5a_08bbaa_odBoxOk 6
      ⟨41, 43, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_20 :
    m5a_08bbaa_odBoxOk 6
      ⟨43, 45, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_21 :
    m5a_08bbaa_odBoxOk 6
      ⟨45, 47, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_22 :
    m5a_08bbaa_odBoxOk 6
      ⟨47, 49, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_23 :
    m5a_08bbaa_odBoxOk 6
      ⟨49, 51, 4, 28, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_24 :
    m5a_08bbaa_odBoxOk 6
      ⟨51, 55, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_25 :
    m5a_08bbaa_odBoxOk 6
      ⟨55, 59, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_26 :
    m5a_08bbaa_odBoxOk 6
      ⟨59, 63, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_27 :
    m5a_08bbaa_odBoxOk 6
      ⟨63, 67, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_28 :
    m5a_08bbaa_odBoxOk 6
      ⟨67, 71, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_29 :
    m5a_08bbaa_odBoxOk 6
      ⟨71, 75, 4, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_30 :
    m5a_08bbaa_odBoxOk 6
      ⟨75, 79, 4, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_31 :
    m5a_08bbaa_odBoxOk 6
      ⟨79, 83, 4, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_32 :
    m5a_08bbaa_odBoxOk 6
      ⟨83, 91, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_33 :
    m5a_08bbaa_odBoxOk 6
      ⟨91, 99, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_34 :
    m5a_08bbaa_odBoxOk 6
      ⟨99, 107, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_35 :
    m5a_08bbaa_odBoxOk 6
      ⟨107, 115, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_36 :
    m5a_08bbaa_odBoxOk 6
      ⟨115, 123, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_37 :
    m5a_08bbaa_odBoxOk 6
      ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_38 :
    m5a_08bbaa_odBoxOk 6
      ⟨131, 139, 4, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_39 :
    m5a_08bbaa_odBoxOk 6
      ⟨139, 147, 4, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od6_40 :
    m5a_08bbaa_odBoxOk 6
      ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbaa_od6_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 6
      40 1 7 1 m5a_08bbaa_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od6_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od7_0 :
    m5a_08bbaa_odBoxOk 7
      ⟨32, 33, 4, 32, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_1 :
    m5a_08bbaa_odBoxOk 7
      ⟨33, 34, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_2 :
    m5a_08bbaa_odBoxOk 7
      ⟨68, 69, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_3 :
    m5a_08bbaa_odBoxOk 7
      ⟨69, 71, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_4 :
    m5a_08bbaa_odBoxOk 7
      ⟨71, 73, 8, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_5 :
    m5a_08bbaa_odBoxOk 7
      ⟨73, 75, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_6 :
    m5a_08bbaa_odBoxOk 7
      ⟨75, 77, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_7 :
    m5a_08bbaa_odBoxOk 7
      ⟨77, 81, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_8 :
    m5a_08bbaa_odBoxOk 7
      ⟨81, 85, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_9 :
    m5a_08bbaa_odBoxOk 7
      ⟨85, 89, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_10 :
    m5a_08bbaa_odBoxOk 7
      ⟨89, 93, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_11 :
    m5a_08bbaa_odBoxOk 7
      ⟨93, 97, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_12 :
    m5a_08bbaa_odBoxOk 7
      ⟨97, 101, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_13 :
    m5a_08bbaa_odBoxOk 7
      ⟨101, 109, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_14 :
    m5a_08bbaa_odBoxOk 7
      ⟨109, 117, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_15 :
    m5a_08bbaa_odBoxOk 7
      ⟨117, 125, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_16 :
    m5a_08bbaa_odBoxOk 7
      ⟨125, 133, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_17 :
    m5a_08bbaa_odBoxOk 7
      ⟨133, 141, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_18 :
    m5a_08bbaa_odBoxOk 7
      ⟨141, 149, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_19 :
    m5a_08bbaa_odBoxOk 7
      ⟨149, 165, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_20 :
    m5a_08bbaa_odBoxOk 7
      ⟨165, 181, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_21 :
    m5a_08bbaa_odBoxOk 7
      ⟨181, 197, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_22 :
    m5a_08bbaa_odBoxOk 7
      ⟨197, 213, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_23 :
    m5a_08bbaa_odBoxOk 7
      ⟨213, 229, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_24 :
    m5a_08bbaa_odBoxOk 7
      ⟨229, 245, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_25 :
    m5a_08bbaa_odBoxOk 7
      ⟨245, 277, 8, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_26 :
    m5a_08bbaa_odBoxOk 7
      ⟨277, 309, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od7_27 :
    m5a_08bbaa_odBoxOk 7
      ⟨309, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbaa_od7_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 7
      40 1 8 1 m5a_08bbaa_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od7_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od8_0 :
    m5a_08bbaa_odBoxOk 8
      ⟨36, 37, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_1 :
    m5a_08bbaa_odBoxOk 8
      ⟨37, 38, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_2 :
    m5a_08bbaa_odBoxOk 8
      ⟨76, 77, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_3 :
    m5a_08bbaa_odBoxOk 8
      ⟨77, 79, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_4 :
    m5a_08bbaa_odBoxOk 8
      ⟨79, 81, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_5 :
    m5a_08bbaa_odBoxOk 8
      ⟨81, 83, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_6 :
    m5a_08bbaa_odBoxOk 8
      ⟨83, 85, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_7 :
    m5a_08bbaa_odBoxOk 8
      ⟨85, 87, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_8 :
    m5a_08bbaa_odBoxOk 8
      ⟨87, 91, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_9 :
    m5a_08bbaa_odBoxOk 8
      ⟨91, 95, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_10 :
    m5a_08bbaa_odBoxOk 8
      ⟨95, 99, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_11 :
    m5a_08bbaa_odBoxOk 8
      ⟨99, 103, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_12 :
    m5a_08bbaa_odBoxOk 8
      ⟨103, 107, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_13 :
    m5a_08bbaa_odBoxOk 8
      ⟨107, 111, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_14 :
    m5a_08bbaa_odBoxOk 8
      ⟨111, 119, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_15 :
    m5a_08bbaa_odBoxOk 8
      ⟨119, 127, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_16 :
    m5a_08bbaa_odBoxOk 8
      ⟨127, 135, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_17 :
    m5a_08bbaa_odBoxOk 8
      ⟨135, 143, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_18 :
    m5a_08bbaa_odBoxOk 8
      ⟨143, 151, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_19 :
    m5a_08bbaa_odBoxOk 8
      ⟨151, 159, 8, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_20 :
    m5a_08bbaa_odBoxOk 8
      ⟨159, 167, 8, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_21 :
    m5a_08bbaa_odBoxOk 8
      ⟨167, 183, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_22 :
    m5a_08bbaa_odBoxOk 8
      ⟨183, 199, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_23 :
    m5a_08bbaa_odBoxOk 8
      ⟨199, 215, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_24 :
    m5a_08bbaa_odBoxOk 8
      ⟨215, 231, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_25 :
    m5a_08bbaa_odBoxOk 8
      ⟨231, 247, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_26 :
    m5a_08bbaa_odBoxOk 8
      ⟨247, 263, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_27 :
    m5a_08bbaa_odBoxOk 8
      ⟨263, 279, 8, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_28 :
    m5a_08bbaa_odBoxOk 8
      ⟨279, 295, 8, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od8_29 :
    m5a_08bbaa_odBoxOk 8
      ⟨295, 320, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbaa_od8_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 8
      40 1 9 1 m5a_08bbaa_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od8_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od9_0 :
    m5a_08bbaa_odBoxOk 9
      ⟨40, 41, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_1 :
    m5a_08bbaa_odBoxOk 9
      ⟨41, 42, 4, 30, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_2 :
    m5a_08bbaa_odBoxOk 9
      ⟨42, 43, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_3 :
    m5a_08bbaa_odBoxOk 9
      ⟨43, 44, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_4 :
    m5a_08bbaa_odBoxOk 9
      ⟨22, 23, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_5 :
    m5a_08bbaa_odBoxOk 9
      ⟨23, 24, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_6 :
    m5a_08bbaa_odBoxOk 9
      ⟨24, 25, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_7 :
    m5a_08bbaa_odBoxOk 9
      ⟨25, 26, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_8 :
    m5a_08bbaa_odBoxOk 9
      ⟨13, 14, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_9 :
    m5a_08bbaa_odBoxOk 9
      ⟨14, 15, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_10 :
    m5a_08bbaa_odBoxOk 9
      ⟨15, 16, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_11 :
    m5a_08bbaa_odBoxOk 9
      ⟨16, 17, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_12 :
    m5a_08bbaa_odBoxOk 9
      ⟨17, 18, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_13 :
    m5a_08bbaa_odBoxOk 9
      ⟨18, 19, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_14 :
    m5a_08bbaa_odBoxOk 9
      ⟨19, 21, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_15 :
    m5a_08bbaa_odBoxOk 9
      ⟨21, 23, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_16 :
    m5a_08bbaa_odBoxOk 9
      ⟨23, 25, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_17 :
    m5a_08bbaa_odBoxOk 9
      ⟨25, 27, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_18 :
    m5a_08bbaa_odBoxOk 9
      ⟨27, 29, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_19 :
    m5a_08bbaa_odBoxOk 9
      ⟨29, 31, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_20 :
    m5a_08bbaa_odBoxOk 9
      ⟨31, 35, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_21 :
    m5a_08bbaa_odBoxOk 9
      ⟨35, 39, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od9_22 :
    m5a_08bbaa_odBoxOk 9
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbaa_od9_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 9
      40 1 10 1 m5a_08bbaa_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od9_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od10_0 :
    m5a_08bbaa_odBoxOk 10
      ⟨44, 45, 4, 29, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_1 :
    m5a_08bbaa_odBoxOk 10
      ⟨45, 46, 4, 29, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_2 :
    m5a_08bbaa_odBoxOk 10
      ⟨46, 47, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_3 :
    m5a_08bbaa_odBoxOk 10
      ⟨47, 48, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_4 :
    m5a_08bbaa_odBoxOk 10
      ⟨48, 49, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_5 :
    m5a_08bbaa_odBoxOk 10
      ⟨49, 50, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_6 :
    m5a_08bbaa_odBoxOk 10
      ⟨25, 26, 2, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_7 :
    m5a_08bbaa_odBoxOk 10
      ⟨26, 27, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_8 :
    m5a_08bbaa_odBoxOk 10
      ⟨27, 28, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_9 :
    m5a_08bbaa_odBoxOk 10
      ⟨28, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_10 :
    m5a_08bbaa_odBoxOk 10
      ⟨29, 30, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_11 :
    m5a_08bbaa_odBoxOk 10
      ⟨15, 16, 1, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_12 :
    m5a_08bbaa_odBoxOk 10
      ⟨16, 17, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_13 :
    m5a_08bbaa_odBoxOk 10
      ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_14 :
    m5a_08bbaa_odBoxOk 10
      ⟨18, 19, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_15 :
    m5a_08bbaa_odBoxOk 10
      ⟨19, 20, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_16 :
    m5a_08bbaa_odBoxOk 10
      ⟨20, 21, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_17 :
    m5a_08bbaa_odBoxOk 10
      ⟨21, 22, 1, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_18 :
    m5a_08bbaa_odBoxOk 10
      ⟨22, 24, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_19 :
    m5a_08bbaa_odBoxOk 10
      ⟨24, 26, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_20 :
    m5a_08bbaa_odBoxOk 10
      ⟨26, 28, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_21 :
    m5a_08bbaa_odBoxOk 10
      ⟨28, 30, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_22 :
    m5a_08bbaa_odBoxOk 10
      ⟨30, 32, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_23 :
    m5a_08bbaa_odBoxOk 10
      ⟨32, 34, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_24 :
    m5a_08bbaa_odBoxOk 10
      ⟨34, 36, 1, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_25 :
    m5a_08bbaa_odBoxOk 10
      ⟨36, 38, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od10_26 :
    m5a_08bbaa_odBoxOk 10
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbaa_od10_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 10
      40 1 11 1 m5a_08bbaa_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od10_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od11_0 :
    m5a_08bbaa_odBoxOk 11
      ⟨48, 49, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_1 :
    m5a_08bbaa_odBoxOk 11
      ⟨49, 50, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_2 :
    m5a_08bbaa_odBoxOk 11
      ⟨50, 51, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_3 :
    m5a_08bbaa_odBoxOk 11
      ⟨51, 52, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_4 :
    m5a_08bbaa_odBoxOk 11
      ⟨26, 27, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_5 :
    m5a_08bbaa_odBoxOk 11
      ⟨27, 28, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_6 :
    m5a_08bbaa_odBoxOk 11
      ⟨28, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_7 :
    m5a_08bbaa_odBoxOk 11
      ⟨29, 31, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_8 :
    m5a_08bbaa_odBoxOk 11
      ⟨31, 33, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_9 :
    m5a_08bbaa_odBoxOk 11
      ⟨33, 35, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_10 :
    m5a_08bbaa_odBoxOk 11
      ⟨35, 37, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_11 :
    m5a_08bbaa_odBoxOk 11
      ⟨37, 39, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_12 :
    m5a_08bbaa_odBoxOk 11
      ⟨39, 43, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_13 :
    m5a_08bbaa_odBoxOk 11
      ⟨43, 47, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_14 :
    m5a_08bbaa_odBoxOk 11
      ⟨47, 51, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_15 :
    m5a_08bbaa_odBoxOk 11
      ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_16 :
    m5a_08bbaa_odBoxOk 11
      ⟨55, 59, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_17 :
    m5a_08bbaa_odBoxOk 11
      ⟨59, 63, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_18 :
    m5a_08bbaa_odBoxOk 11
      ⟨63, 71, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_19 :
    m5a_08bbaa_odBoxOk 11
      ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od11_20 :
    m5a_08bbaa_odBoxOk 11
      ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbaa_od11_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 11
      40 1 12 1 m5a_08bbaa_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od11_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od12_0 :
    m5a_08bbaa_odBoxOk 12
      ⟨52, 53, 4, 27, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_1 :
    m5a_08bbaa_odBoxOk 12
      ⟨53, 55, 4, 27, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_2 :
    m5a_08bbaa_odBoxOk 12
      ⟨55, 56, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_3 :
    m5a_08bbaa_odBoxOk 12
      ⟨28, 29, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_4 :
    m5a_08bbaa_odBoxOk 12
      ⟨29, 30, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_5 :
    m5a_08bbaa_odBoxOk 12
      ⟨30, 31, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_6 :
    m5a_08bbaa_odBoxOk 12
      ⟨31, 32, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_7 :
    m5a_08bbaa_odBoxOk 12
      ⟨32, 33, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_8 :
    m5a_08bbaa_odBoxOk 12
      ⟨33, 34, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_9 :
    m5a_08bbaa_odBoxOk 12
      ⟨17, 18, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_10 :
    m5a_08bbaa_odBoxOk 12
      ⟨18, 19, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_11 :
    m5a_08bbaa_odBoxOk 12
      ⟨19, 20, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_12 :
    m5a_08bbaa_odBoxOk 12
      ⟨20, 21, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_13 :
    m5a_08bbaa_odBoxOk 12
      ⟨21, 22, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_14 :
    m5a_08bbaa_odBoxOk 12
      ⟨22, 23, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_15 :
    m5a_08bbaa_odBoxOk 12
      ⟨23, 25, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_16 :
    m5a_08bbaa_odBoxOk 12
      ⟨25, 27, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_17 :
    m5a_08bbaa_odBoxOk 12
      ⟨27, 29, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_18 :
    m5a_08bbaa_odBoxOk 12
      ⟨29, 31, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_19 :
    m5a_08bbaa_odBoxOk 12
      ⟨31, 33, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_20 :
    m5a_08bbaa_odBoxOk 12
      ⟨33, 35, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_21 :
    m5a_08bbaa_odBoxOk 12
      ⟨35, 37, 1, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od12_22 :
    m5a_08bbaa_odBoxOk 12
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbaa_od12_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 12
      40 1 13 1 m5a_08bbaa_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od12_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od13_0 :
    m5a_08bbaa_odBoxOk 13
      ⟨56, 57, 4, 26, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_1 :
    m5a_08bbaa_odBoxOk 13
      ⟨57, 58, 4, 26, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_2 :
    m5a_08bbaa_odBoxOk 13
      ⟨58, 59, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_3 :
    m5a_08bbaa_odBoxOk 13
      ⟨59, 61, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_4 :
    m5a_08bbaa_odBoxOk 13
      ⟨61, 63, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_5 :
    m5a_08bbaa_odBoxOk 13
      ⟨63, 67, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_6 :
    m5a_08bbaa_odBoxOk 13
      ⟨67, 71, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_7 :
    m5a_08bbaa_odBoxOk 13
      ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_8 :
    m5a_08bbaa_odBoxOk 13
      ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_9 :
    m5a_08bbaa_odBoxOk 13
      ⟨79, 87, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_10 :
    m5a_08bbaa_odBoxOk 13
      ⟨87, 95, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_11 :
    m5a_08bbaa_odBoxOk 13
      ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_12 :
    m5a_08bbaa_odBoxOk 13
      ⟨103, 111, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_13 :
    m5a_08bbaa_odBoxOk 13
      ⟨111, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_14 :
    m5a_08bbaa_odBoxOk 13
      ⟨119, 127, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_15 :
    m5a_08bbaa_odBoxOk 13
      ⟨127, 135, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_16 :
    m5a_08bbaa_odBoxOk 13
      ⟨135, 151, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od13_17 :
    m5a_08bbaa_odBoxOk 13
      ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbaa_od13_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 13
      40 1 14 1 m5a_08bbaa_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od13_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od14_0 :
    m5a_08bbaa_odBoxOk 14
      ⟨30, 31, 2, 25, 5, 3, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_1 :
    m5a_08bbaa_odBoxOk 14
      ⟨62, 63, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_2 :
    m5a_08bbaa_odBoxOk 14
      ⟨63, 65, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_3 :
    m5a_08bbaa_odBoxOk 14
      ⟨65, 67, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_4 :
    m5a_08bbaa_odBoxOk 14
      ⟨67, 69, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_5 :
    m5a_08bbaa_odBoxOk 14
      ⟨69, 71, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_6 :
    m5a_08bbaa_odBoxOk 14
      ⟨71, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_7 :
    m5a_08bbaa_odBoxOk 14
      ⟨73, 75, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_8 :
    m5a_08bbaa_odBoxOk 14
      ⟨75, 79, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_9 :
    m5a_08bbaa_odBoxOk 14
      ⟨79, 83, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_10 :
    m5a_08bbaa_odBoxOk 14
      ⟨83, 87, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_11 :
    m5a_08bbaa_odBoxOk 14
      ⟨87, 91, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_12 :
    m5a_08bbaa_odBoxOk 14
      ⟨91, 95, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_13 :
    m5a_08bbaa_odBoxOk 14
      ⟨95, 99, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_14 :
    m5a_08bbaa_odBoxOk 14
      ⟨99, 107, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_15 :
    m5a_08bbaa_odBoxOk 14
      ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_16 :
    m5a_08bbaa_odBoxOk 14
      ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_17 :
    m5a_08bbaa_odBoxOk 14
      ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_18 :
    m5a_08bbaa_odBoxOk 14
      ⟨131, 139, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_19 :
    m5a_08bbaa_odBoxOk 14
      ⟨139, 147, 4, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od14_20 :
    m5a_08bbaa_odBoxOk 14
      ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbaa_od14_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 14
      40 1 15 1 m5a_08bbaa_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od14_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od15_0 :
    m5a_08bbaa_odBoxOk 15
      ⟨64, 65, 4, 24, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od15_1 :
    m5a_08bbaa_odBoxOk 15
      ⟨65, 67, 4, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od15_2 :
    m5a_08bbaa_odBoxOk 15
      ⟨67, 69, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od15_3 :
    m5a_08bbaa_odBoxOk 15
      ⟨69, 71, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od15_4 :
    m5a_08bbaa_odBoxOk 15
      ⟨71, 75, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od15_5 :
    m5a_08bbaa_odBoxOk 15
      ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od15_6 :
    m5a_08bbaa_odBoxOk 15
      ⟨79, 83, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od15_7 :
    m5a_08bbaa_odBoxOk 15
      ⟨83, 91, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od15_8 :
    m5a_08bbaa_odBoxOk 15
      ⟨91, 99, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od15_9 :
    m5a_08bbaa_odBoxOk 15
      ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od15_10 :
    m5a_08bbaa_odBoxOk 15
      ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od15_11 :
    m5a_08bbaa_odBoxOk 15
      ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od15_12 :
    m5a_08bbaa_odBoxOk 15
      ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od15_13 :
    m5a_08bbaa_odBoxOk 15
      ⟨131, 147, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od15_14 :
    m5a_08bbaa_odBoxOk 15
      ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbaa_od15_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 15
      40 1 16 1 m5a_08bbaa_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od15_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od16_0 :
    m5a_08bbaa_odBoxOk 16
      ⟨34, 35, 2, 23, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_1 :
    m5a_08bbaa_odBoxOk 16
      ⟨70, 71, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_2 :
    m5a_08bbaa_odBoxOk 16
      ⟨71, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_3 :
    m5a_08bbaa_odBoxOk 16
      ⟨73, 75, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_4 :
    m5a_08bbaa_odBoxOk 16
      ⟨75, 77, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_5 :
    m5a_08bbaa_odBoxOk 16
      ⟨77, 79, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_6 :
    m5a_08bbaa_odBoxOk 16
      ⟨79, 81, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_7 :
    m5a_08bbaa_odBoxOk 16
      ⟨81, 85, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_8 :
    m5a_08bbaa_odBoxOk 16
      ⟨85, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_9 :
    m5a_08bbaa_odBoxOk 16
      ⟨89, 93, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_10 :
    m5a_08bbaa_odBoxOk 16
      ⟨93, 97, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_11 :
    m5a_08bbaa_odBoxOk 16
      ⟨97, 101, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_12 :
    m5a_08bbaa_odBoxOk 16
      ⟨101, 105, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_13 :
    m5a_08bbaa_odBoxOk 16
      ⟨105, 113, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_14 :
    m5a_08bbaa_odBoxOk 16
      ⟨113, 121, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_15 :
    m5a_08bbaa_odBoxOk 16
      ⟨121, 129, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_16 :
    m5a_08bbaa_odBoxOk 16
      ⟨129, 137, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_17 :
    m5a_08bbaa_odBoxOk 16
      ⟨137, 145, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_18 :
    m5a_08bbaa_odBoxOk 16
      ⟨290, 305, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od16_19 :
    m5a_08bbaa_odBoxOk 16
      ⟨305, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbaa_od16_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 16
      40 1 17 1 m5a_08bbaa_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od16_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od17_0 :
    m5a_08bbaa_odBoxOk 17
      ⟨36, 37, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od17_1 :
    m5a_08bbaa_odBoxOk 17
      ⟨74, 75, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od17_2 :
    m5a_08bbaa_odBoxOk 17
      ⟨75, 77, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od17_3 :
    m5a_08bbaa_odBoxOk 17
      ⟨77, 81, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od17_4 :
    m5a_08bbaa_odBoxOk 17
      ⟨81, 85, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od17_5 :
    m5a_08bbaa_odBoxOk 17
      ⟨85, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od17_6 :
    m5a_08bbaa_odBoxOk 17
      ⟨89, 97, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od17_7 :
    m5a_08bbaa_odBoxOk 17
      ⟨97, 105, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od17_8 :
    m5a_08bbaa_odBoxOk 17
      ⟨105, 113, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od17_9 :
    m5a_08bbaa_odBoxOk 17
      ⟨113, 121, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od17_10 :
    m5a_08bbaa_odBoxOk 17
      ⟨121, 129, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od17_11 :
    m5a_08bbaa_odBoxOk 17
      ⟨129, 137, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od17_12 :
    m5a_08bbaa_odBoxOk 17
      ⟨137, 153, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od17_13 :
    m5a_08bbaa_odBoxOk 17
      ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbaa_od17_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 17
      40 1 18 1 m5a_08bbaa_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od17_13 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
