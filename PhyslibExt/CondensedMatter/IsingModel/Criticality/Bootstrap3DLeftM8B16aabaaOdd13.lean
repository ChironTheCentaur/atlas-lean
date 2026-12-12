/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaCore

/-!
# Mixed Odd Chunk 13 for `[0.5165,0.51675]x[1.28,1.280625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [22..42]` for `m8b_16aabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16aabaa_od22_0 :
    m8b_16aabaa_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_1 :
    m8b_16aabaa_odBoxOk 22
      ⟨93, 95, 4, 25, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_2 :
    m8b_16aabaa_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_3 :
    m8b_16aabaa_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_4 :
    m8b_16aabaa_odBoxOk 22
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_5 :
    m8b_16aabaa_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_6 :
    m8b_16aabaa_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_7 :
    m8b_16aabaa_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_8 :
    m8b_16aabaa_odBoxOk 22
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_9 :
    m8b_16aabaa_odBoxOk 22
      ⟨109, 113, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_10 :
    m8b_16aabaa_odBoxOk 22
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_11 :
    m8b_16aabaa_odBoxOk 22
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_12 :
    m8b_16aabaa_odBoxOk 22
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_13 :
    m8b_16aabaa_odBoxOk 22
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_14 :
    m8b_16aabaa_odBoxOk 22
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_15 :
    m8b_16aabaa_odBoxOk 22
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_16 :
    m8b_16aabaa_odBoxOk 22
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_17 :
    m8b_16aabaa_odBoxOk 22
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_18 :
    m8b_16aabaa_odBoxOk 22
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_19 :
    m8b_16aabaa_odBoxOk 22
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_20 :
    m8b_16aabaa_odBoxOk 22
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_21 :
    m8b_16aabaa_odBoxOk 22
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_22 :
    m8b_16aabaa_odBoxOk 22
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_23 :
    m8b_16aabaa_odBoxOk 22
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_24 :
    m8b_16aabaa_odBoxOk 22
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_25 :
    m8b_16aabaa_odBoxOk 22
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_26 :
    m8b_16aabaa_odBoxOk 22
      ⟨177, 181, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_27 :
    m8b_16aabaa_odBoxOk 22
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od22_28 :
    m8b_16aabaa_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 22
      48 1 23 1 m8b_16aabaa_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od22_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od23_0 :
    m8b_16aabaa_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_1 :
    m8b_16aabaa_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_2 :
    m8b_16aabaa_odBoxOk 23
      ⟨99, 101, 4, 24, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_3 :
    m8b_16aabaa_odBoxOk 23
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_4 :
    m8b_16aabaa_odBoxOk 23
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_5 :
    m8b_16aabaa_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_6 :
    m8b_16aabaa_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_7 :
    m8b_16aabaa_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_8 :
    m8b_16aabaa_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_9 :
    m8b_16aabaa_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_10 :
    m8b_16aabaa_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_11 :
    m8b_16aabaa_odBoxOk 23
      ⟨117, 121, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_12 :
    m8b_16aabaa_odBoxOk 23
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_13 :
    m8b_16aabaa_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_14 :
    m8b_16aabaa_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_15 :
    m8b_16aabaa_odBoxOk 23
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_16 :
    m8b_16aabaa_odBoxOk 23
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_17 :
    m8b_16aabaa_odBoxOk 23
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_18 :
    m8b_16aabaa_odBoxOk 23
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_19 :
    m8b_16aabaa_odBoxOk 23
      ⟨149, 157, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_20 :
    m8b_16aabaa_odBoxOk 23
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_21 :
    m8b_16aabaa_odBoxOk 23
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_22 :
    m8b_16aabaa_odBoxOk 23
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od23_23 :
    m8b_16aabaa_odBoxOk 23
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 23
      48 1 24 1 m8b_16aabaa_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od23_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od24_0 :
    m8b_16aabaa_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_1 :
    m8b_16aabaa_odBoxOk 24
      ⟨51, 52, 2, 23, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_2 :
    m8b_16aabaa_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_3 :
    m8b_16aabaa_odBoxOk 24
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_4 :
    m8b_16aabaa_odBoxOk 24
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_5 :
    m8b_16aabaa_odBoxOk 24
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_6 :
    m8b_16aabaa_odBoxOk 24
      ⟨28, 29, 1, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_7 :
    m8b_16aabaa_odBoxOk 24
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_8 :
    m8b_16aabaa_odBoxOk 24
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_9 :
    m8b_16aabaa_odBoxOk 24
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_10 :
    m8b_16aabaa_odBoxOk 24
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_11 :
    m8b_16aabaa_odBoxOk 24
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_12 :
    m8b_16aabaa_odBoxOk 24
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_13 :
    m8b_16aabaa_odBoxOk 24
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_14 :
    m8b_16aabaa_odBoxOk 24
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_15 :
    m8b_16aabaa_odBoxOk 24
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_16 :
    m8b_16aabaa_odBoxOk 24
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_17 :
    m8b_16aabaa_odBoxOk 24
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_18 :
    m8b_16aabaa_odBoxOk 24
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_19 :
    m8b_16aabaa_odBoxOk 24
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_20 :
    m8b_16aabaa_odBoxOk 24
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_21 :
    m8b_16aabaa_odBoxOk 24
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_22 :
    m8b_16aabaa_odBoxOk 24
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_23 :
    m8b_16aabaa_odBoxOk 24
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_24 :
    m8b_16aabaa_odBoxOk 24
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od24_25 :
    m8b_16aabaa_odBoxOk 24
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 24
      48 1 25 1 m8b_16aabaa_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od24_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od25_0 :
    m8b_16aabaa_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_1 :
    m8b_16aabaa_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_2 :
    m8b_16aabaa_odBoxOk 25
      ⟨107, 109, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_3 :
    m8b_16aabaa_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_4 :
    m8b_16aabaa_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_5 :
    m8b_16aabaa_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_6 :
    m8b_16aabaa_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_7 :
    m8b_16aabaa_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_8 :
    m8b_16aabaa_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_9 :
    m8b_16aabaa_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_10 :
    m8b_16aabaa_odBoxOk 25
      ⟨123, 127, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_11 :
    m8b_16aabaa_odBoxOk 25
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_12 :
    m8b_16aabaa_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_13 :
    m8b_16aabaa_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_14 :
    m8b_16aabaa_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_15 :
    m8b_16aabaa_odBoxOk 25
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_16 :
    m8b_16aabaa_odBoxOk 25
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_17 :
    m8b_16aabaa_odBoxOk 25
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_18 :
    m8b_16aabaa_odBoxOk 25
      ⟨155, 163, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_19 :
    m8b_16aabaa_odBoxOk 25
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_20 :
    m8b_16aabaa_odBoxOk 25
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_21 :
    m8b_16aabaa_odBoxOk 25
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od25_22 :
    m8b_16aabaa_odBoxOk 25
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 25
      48 1 26 1 m8b_16aabaa_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od25_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od26_0 :
    m8b_16aabaa_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_1 :
    m8b_16aabaa_odBoxOk 26
      ⟨55, 56, 2, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_2 :
    m8b_16aabaa_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_3 :
    m8b_16aabaa_odBoxOk 26
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_4 :
    m8b_16aabaa_odBoxOk 26
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_5 :
    m8b_16aabaa_odBoxOk 26
      ⟨59, 61, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_6 :
    m8b_16aabaa_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_7 :
    m8b_16aabaa_odBoxOk 26
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_8 :
    m8b_16aabaa_odBoxOk 26
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_9 :
    m8b_16aabaa_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_10 :
    m8b_16aabaa_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_11 :
    m8b_16aabaa_odBoxOk 26
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_12 :
    m8b_16aabaa_odBoxOk 26
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_13 :
    m8b_16aabaa_odBoxOk 26
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_14 :
    m8b_16aabaa_odBoxOk 26
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_15 :
    m8b_16aabaa_odBoxOk 26
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_16 :
    m8b_16aabaa_odBoxOk 26
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_17 :
    m8b_16aabaa_odBoxOk 26
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_18 :
    m8b_16aabaa_odBoxOk 26
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_19 :
    m8b_16aabaa_odBoxOk 26
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_20 :
    m8b_16aabaa_odBoxOk 26
      ⟨89, 91, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_21 :
    m8b_16aabaa_odBoxOk 26
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od26_22 :
    m8b_16aabaa_odBoxOk 26
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 26
      48 1 27 1 m8b_16aabaa_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od26_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od27_0 :
    m8b_16aabaa_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_1 :
    m8b_16aabaa_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_2 :
    m8b_16aabaa_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_3 :
    m8b_16aabaa_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_4 :
    m8b_16aabaa_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_5 :
    m8b_16aabaa_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_6 :
    m8b_16aabaa_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_7 :
    m8b_16aabaa_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_8 :
    m8b_16aabaa_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_9 :
    m8b_16aabaa_odBoxOk 27
      ⟨129, 133, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_10 :
    m8b_16aabaa_odBoxOk 27
      ⟨133, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_11 :
    m8b_16aabaa_odBoxOk 27
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_12 :
    m8b_16aabaa_odBoxOk 27
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_13 :
    m8b_16aabaa_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_14 :
    m8b_16aabaa_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_15 :
    m8b_16aabaa_odBoxOk 27
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_16 :
    m8b_16aabaa_odBoxOk 27
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_17 :
    m8b_16aabaa_odBoxOk 27
      ⟨161, 169, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_18 :
    m8b_16aabaa_odBoxOk 27
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_19 :
    m8b_16aabaa_odBoxOk 27
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od27_20 :
    m8b_16aabaa_odBoxOk 27
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 27
      48 1 28 1 m8b_16aabaa_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od27_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od28_0 :
    m8b_16aabaa_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_1 :
    m8b_16aabaa_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_2 :
    m8b_16aabaa_odBoxOk 28
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_3 :
    m8b_16aabaa_odBoxOk 28
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_4 :
    m8b_16aabaa_odBoxOk 28
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_5 :
    m8b_16aabaa_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_6 :
    m8b_16aabaa_odBoxOk 28
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_7 :
    m8b_16aabaa_odBoxOk 28
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_8 :
    m8b_16aabaa_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_9 :
    m8b_16aabaa_odBoxOk 28
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_10 :
    m8b_16aabaa_odBoxOk 28
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_11 :
    m8b_16aabaa_odBoxOk 28
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_12 :
    m8b_16aabaa_odBoxOk 28
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_13 :
    m8b_16aabaa_odBoxOk 28
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_14 :
    m8b_16aabaa_odBoxOk 28
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_15 :
    m8b_16aabaa_odBoxOk 28
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_16 :
    m8b_16aabaa_odBoxOk 28
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_17 :
    m8b_16aabaa_odBoxOk 28
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_18 :
    m8b_16aabaa_odBoxOk 28
      ⟨45, 47, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od28_19 :
    m8b_16aabaa_odBoxOk 28
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 28
      48 1 29 1 m8b_16aabaa_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od28_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od29_0 :
    m8b_16aabaa_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_1 :
    m8b_16aabaa_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_2 :
    m8b_16aabaa_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_3 :
    m8b_16aabaa_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_4 :
    m8b_16aabaa_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_5 :
    m8b_16aabaa_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_6 :
    m8b_16aabaa_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_7 :
    m8b_16aabaa_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_8 :
    m8b_16aabaa_odBoxOk 29
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_9 :
    m8b_16aabaa_odBoxOk 29
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_10 :
    m8b_16aabaa_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_11 :
    m8b_16aabaa_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_12 :
    m8b_16aabaa_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_13 :
    m8b_16aabaa_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_14 :
    m8b_16aabaa_odBoxOk 29
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_15 :
    m8b_16aabaa_odBoxOk 29
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_16 :
    m8b_16aabaa_odBoxOk 29
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_17 :
    m8b_16aabaa_odBoxOk 29
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od29_18 :
    m8b_16aabaa_odBoxOk 29
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 29
      48 1 30 1 m8b_16aabaa_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od29_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od30_0 :
    m8b_16aabaa_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_1 :
    m8b_16aabaa_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_2 :
    m8b_16aabaa_odBoxOk 30
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_3 :
    m8b_16aabaa_odBoxOk 30
      ⟨65, 67, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_4 :
    m8b_16aabaa_odBoxOk 30
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_5 :
    m8b_16aabaa_odBoxOk 30
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_6 :
    m8b_16aabaa_odBoxOk 30
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_7 :
    m8b_16aabaa_odBoxOk 30
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_8 :
    m8b_16aabaa_odBoxOk 30
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_9 :
    m8b_16aabaa_odBoxOk 30
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_10 :
    m8b_16aabaa_odBoxOk 30
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_11 :
    m8b_16aabaa_odBoxOk 30
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_12 :
    m8b_16aabaa_odBoxOk 30
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_13 :
    m8b_16aabaa_odBoxOk 30
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_14 :
    m8b_16aabaa_odBoxOk 30
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_15 :
    m8b_16aabaa_odBoxOk 30
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od30_16 :
    m8b_16aabaa_odBoxOk 30
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 30
      48 1 31 1 m8b_16aabaa_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od30_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od31_0 :
    m8b_16aabaa_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_1 :
    m8b_16aabaa_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_2 :
    m8b_16aabaa_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_3 :
    m8b_16aabaa_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_4 :
    m8b_16aabaa_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_5 :
    m8b_16aabaa_odBoxOk 31
      ⟨137, 141, 4, 14, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_6 :
    m8b_16aabaa_odBoxOk 31
      ⟨141, 145, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_7 :
    m8b_16aabaa_odBoxOk 31
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_8 :
    m8b_16aabaa_odBoxOk 31
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_9 :
    m8b_16aabaa_odBoxOk 31
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_10 :
    m8b_16aabaa_odBoxOk 31
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_11 :
    m8b_16aabaa_odBoxOk 31
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_12 :
    m8b_16aabaa_odBoxOk 31
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_13 :
    m8b_16aabaa_odBoxOk 31
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_14 :
    m8b_16aabaa_odBoxOk 31
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_15 :
    m8b_16aabaa_odBoxOk 31
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od31_16 :
    m8b_16aabaa_odBoxOk 31
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 31
      48 1 32 1 m8b_16aabaa_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od31_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od32_0 :
    m8b_16aabaa_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od32_1 :
    m8b_16aabaa_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od32_2 :
    m8b_16aabaa_odBoxOk 32
      ⟨34, 35, 1, 14, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od32_3 :
    m8b_16aabaa_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od32_4 :
    m8b_16aabaa_odBoxOk 32
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od32_5 :
    m8b_16aabaa_odBoxOk 32
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od32_6 :
    m8b_16aabaa_odBoxOk 32
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od32_7 :
    m8b_16aabaa_odBoxOk 32
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od32_8 :
    m8b_16aabaa_odBoxOk 32
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od32_9 :
    m8b_16aabaa_odBoxOk 32
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od32_10 :
    m8b_16aabaa_odBoxOk 32
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od32_11 :
    m8b_16aabaa_odBoxOk 32
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od32_12 :
    m8b_16aabaa_odBoxOk 32
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od32_13 :
    m8b_16aabaa_odBoxOk 32
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 32
      48 1 33 1 m8b_16aabaa_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od32_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od33_0 :
    m8b_16aabaa_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od33_1 :
    m8b_16aabaa_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od33_2 :
    m8b_16aabaa_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od33_3 :
    m8b_16aabaa_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od33_4 :
    m8b_16aabaa_odBoxOk 33
      ⟨143, 147, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od33_5 :
    m8b_16aabaa_odBoxOk 33
      ⟨147, 151, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od33_6 :
    m8b_16aabaa_odBoxOk 33
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od33_7 :
    m8b_16aabaa_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od33_8 :
    m8b_16aabaa_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od33_9 :
    m8b_16aabaa_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od33_10 :
    m8b_16aabaa_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od33_11 :
    m8b_16aabaa_odBoxOk 33
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od33_12 :
    m8b_16aabaa_odBoxOk 33
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od33_13 :
    m8b_16aabaa_odBoxOk 33
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od33_14 :
    m8b_16aabaa_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 33
      48 1 34 1 m8b_16aabaa_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od33_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od34_0 :
    m8b_16aabaa_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od34_1 :
    m8b_16aabaa_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od34_2 :
    m8b_16aabaa_odBoxOk 34
      ⟨36, 37, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od34_3 :
    m8b_16aabaa_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od34_4 :
    m8b_16aabaa_odBoxOk 34
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od34_5 :
    m8b_16aabaa_odBoxOk 34
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od34_6 :
    m8b_16aabaa_odBoxOk 34
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od34_7 :
    m8b_16aabaa_odBoxOk 34
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od34_8 :
    m8b_16aabaa_odBoxOk 34
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od34_9 :
    m8b_16aabaa_odBoxOk 34
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od34_10 :
    m8b_16aabaa_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od34_11 :
    m8b_16aabaa_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 34
      48 1 35 1 m8b_16aabaa_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od34_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od35_0 :
    m8b_16aabaa_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od35_1 :
    m8b_16aabaa_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od35_2 :
    m8b_16aabaa_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od35_3 :
    m8b_16aabaa_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od35_4 :
    m8b_16aabaa_odBoxOk 35
      ⟨151, 155, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od35_5 :
    m8b_16aabaa_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od35_6 :
    m8b_16aabaa_odBoxOk 35
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od35_7 :
    m8b_16aabaa_odBoxOk 35
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od35_8 :
    m8b_16aabaa_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od35_9 :
    m8b_16aabaa_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od35_10 :
    m8b_16aabaa_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od35_11 :
    m8b_16aabaa_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od35_12 :
    m8b_16aabaa_odBoxOk 35
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od35_13 :
    m8b_16aabaa_odBoxOk 35
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 35
      48 1 36 1 m8b_16aabaa_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od35_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od36_0 :
    m8b_16aabaa_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od36_1 :
    m8b_16aabaa_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od36_2 :
    m8b_16aabaa_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od36_3 :
    m8b_16aabaa_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od36_4 :
    m8b_16aabaa_odBoxOk 36
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od36_5 :
    m8b_16aabaa_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od36_6 :
    m8b_16aabaa_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od36_7 :
    m8b_16aabaa_odBoxOk 36
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od36_8 :
    m8b_16aabaa_odBoxOk 36
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od36_9 :
    m8b_16aabaa_odBoxOk 36
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od36_10 :
    m8b_16aabaa_odBoxOk 36
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 36
      48 1 37 1 m8b_16aabaa_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od36_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od36_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od37_0 :
    m8b_16aabaa_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od37_1 :
    m8b_16aabaa_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od37_2 :
    m8b_16aabaa_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od37_3 :
    m8b_16aabaa_odBoxOk 37
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od37_4 :
    m8b_16aabaa_odBoxOk 37
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od37_5 :
    m8b_16aabaa_odBoxOk 37
      ⟨163, 167, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od37_6 :
    m8b_16aabaa_odBoxOk 37
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od37_7 :
    m8b_16aabaa_odBoxOk 37
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od37_8 :
    m8b_16aabaa_odBoxOk 37
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od37_9 :
    m8b_16aabaa_odBoxOk 37
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od37_10 :
    m8b_16aabaa_odBoxOk 37
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od37_11 :
    m8b_16aabaa_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 37
      48 1 38 1 m8b_16aabaa_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od37_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od37_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od38_0 :
    m8b_16aabaa_odBoxOk 38
      ⟨78, 79, 2, 9, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od38_1 :
    m8b_16aabaa_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od38_2 :
    m8b_16aabaa_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od38_3 :
    m8b_16aabaa_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od38_4 :
    m8b_16aabaa_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od38_5 :
    m8b_16aabaa_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od38_6 :
    m8b_16aabaa_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od38_7 :
    m8b_16aabaa_odBoxOk 38
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od38_8 :
    m8b_16aabaa_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 38
      48 1 39 1 m8b_16aabaa_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od38_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od39_0 :
    m8b_16aabaa_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od39_1 :
    m8b_16aabaa_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od39_2 :
    m8b_16aabaa_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od39_3 :
    m8b_16aabaa_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od39_4 :
    m8b_16aabaa_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od39_5 :
    m8b_16aabaa_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od39_6 :
    m8b_16aabaa_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od39_7 :
    m8b_16aabaa_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od39_8 :
    m8b_16aabaa_odBoxOk 39
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od39_9 :
    m8b_16aabaa_odBoxOk 39
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 39
      48 1 40 1 m8b_16aabaa_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od39_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od40_0 :
    m8b_16aabaa_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od40_1 :
    m8b_16aabaa_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od40_2 :
    m8b_16aabaa_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od40_3 :
    m8b_16aabaa_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od40_4 :
    m8b_16aabaa_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od40_5 :
    m8b_16aabaa_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od40_6 :
    m8b_16aabaa_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 40
      48 1 41 1 m8b_16aabaa_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od40_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od41_0 :
    m8b_16aabaa_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od41_1 :
    m8b_16aabaa_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od41_2 :
    m8b_16aabaa_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od41_3 :
    m8b_16aabaa_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od41_4 :
    m8b_16aabaa_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od41_5 :
    m8b_16aabaa_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od41_6 :
    m8b_16aabaa_odBoxOk 41
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od41_7 :
    m8b_16aabaa_odBoxOk 41
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 41
      48 1 42 1 m8b_16aabaa_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od41_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od42_0 :
    m8b_16aabaa_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od42_1 :
    m8b_16aabaa_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od42_2 :
    m8b_16aabaa_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od42_3 :
    m8b_16aabaa_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od42_4 :
    m8b_16aabaa_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od42_5 :
    m8b_16aabaa_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 42
      48 1 43 1 m8b_16aabaa_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od42_5 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
