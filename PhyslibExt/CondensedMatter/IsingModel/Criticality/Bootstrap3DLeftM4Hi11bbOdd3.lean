/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi11bbCore

/-!
# Mixed Odd Chunk 3 for `[0.5085,0.509]x[1.268125,1.27]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..5]` for `m4hi_11bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_11bb_od4_0 :
    m4hi_11bb_odBoxOk 4
      ⟨40, 41, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_1 :
    m4hi_11bb_odBoxOk 4
      ⟨41, 42, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_2 :
    m4hi_11bb_odBoxOk 4
      ⟨42, 43, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_3 :
    m4hi_11bb_odBoxOk 4
      ⟨43, 44, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_4 :
    m4hi_11bb_odBoxOk 4
      ⟨44, 45, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_5 :
    m4hi_11bb_odBoxOk 4
      ⟨45, 46, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_6 :
    m4hi_11bb_odBoxOk 4
      ⟨92, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_7 :
    m4hi_11bb_odBoxOk 4
      ⟨93, 94, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_8 :
    m4hi_11bb_odBoxOk 4
      ⟨94, 95, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_9 :
    m4hi_11bb_odBoxOk 4
      ⟨95, 96, 16, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_10 :
    m4hi_11bb_odBoxOk 4
      ⟨192, 193, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_11 :
    m4hi_11bb_odBoxOk 4
      ⟨193, 194, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_12 :
    m4hi_11bb_odBoxOk 4
      ⟨388, 389, 64, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_13 :
    m4hi_11bb_odBoxOk 4
      ⟨389, 391, 64, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_14 :
    m4hi_11bb_odBoxOk 4
      ⟨391, 393, 64, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_15 :
    m4hi_11bb_odBoxOk 4
      ⟨393, 395, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_16 :
    m4hi_11bb_odBoxOk 4
      ⟨395, 399, 64, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_17 :
    m4hi_11bb_odBoxOk 4
      ⟨399, 403, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_18 :
    m4hi_11bb_odBoxOk 4
      ⟨403, 407, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_19 :
    m4hi_11bb_odBoxOk 4
      ⟨407, 415, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_20 :
    m4hi_11bb_odBoxOk 4
      ⟨415, 423, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_21 :
    m4hi_11bb_odBoxOk 4
      ⟨423, 431, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_22 :
    m4hi_11bb_odBoxOk 4
      ⟨431, 439, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_23 :
    m4hi_11bb_odBoxOk 4
      ⟨439, 455, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_24 :
    m4hi_11bb_odBoxOk 4
      ⟨455, 471, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_25 :
    m4hi_11bb_odBoxOk 4
      ⟨471, 487, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_26 :
    m4hi_11bb_odBoxOk 4
      ⟨487, 503, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_27 :
    m4hi_11bb_odBoxOk 4
      ⟨503, 519, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_28 :
    m4hi_11bb_odBoxOk 4
      ⟨519, 535, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_29 :
    m4hi_11bb_odBoxOk 4
      ⟨535, 567, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_30 :
    m4hi_11bb_odBoxOk 4
      ⟨567, 599, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_31 :
    m4hi_11bb_odBoxOk 4
      ⟨599, 631, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_32 :
    m4hi_11bb_odBoxOk 4
      ⟨631, 663, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_33 :
    m4hi_11bb_odBoxOk 4
      ⟨663, 695, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_34 :
    m4hi_11bb_odBoxOk 4
      ⟨695, 727, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_35 :
    m4hi_11bb_odBoxOk 4
      ⟨727, 759, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_36 :
    m4hi_11bb_odBoxOk 4
      ⟨759, 791, 64, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_37 :
    m4hi_11bb_odBoxOk 4
      ⟨791, 855, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_38 :
    m4hi_11bb_odBoxOk 4
      ⟨855, 919, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_39 :
    m4hi_11bb_odBoxOk 4
      ⟨919, 983, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_40 :
    m4hi_11bb_odBoxOk 4
      ⟨983, 1047, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_41 :
    m4hi_11bb_odBoxOk 4
      ⟨1047, 1111, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_42 :
    m4hi_11bb_odBoxOk 4
      ⟨1111, 1175, 64, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_43 :
    m4hi_11bb_odBoxOk 4
      ⟨1175, 1239, 64, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_44 :
    m4hi_11bb_odBoxOk 4
      ⟨1239, 1303, 64, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_45 :
    m4hi_11bb_odBoxOk 4
      ⟨1303, 1367, 64, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_46 :
    m4hi_11bb_odBoxOk 4
      ⟨1367, 1495, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_47 :
    m4hi_11bb_odBoxOk 4
      ⟨1495, 1623, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_48 :
    m4hi_11bb_odBoxOk 4
      ⟨1623, 1751, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_49 :
    m4hi_11bb_odBoxOk 4
      ⟨1751, 1879, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_50 :
    m4hi_11bb_odBoxOk 4
      ⟨1879, 2007, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_51 :
    m4hi_11bb_odBoxOk 4
      ⟨2007, 2135, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_52 :
    m4hi_11bb_odBoxOk 4
      ⟨2135, 2263, 64, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_53 :
    m4hi_11bb_odBoxOk 4
      ⟨2263, 2391, 64, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od4_54 :
    m4hi_11bb_odBoxOk 4
      ⟨2391, 2560, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_11bb_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11bb_pPos m4hi_11bb_pNeg m4hi_11bb_pPosCol m4hi_11bb_pNegCol
      4068 4072 10145 10160 8000 4
      40 1 5 1 m4hi_11bb_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od4_54 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_11bb_od5_0 :
    m4hi_11bb_odBoxOk 5
      ⟨48, 49, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_1 :
    m4hi_11bb_odBoxOk 5
      ⟨49, 50, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_2 :
    m4hi_11bb_odBoxOk 5
      ⟨50, 51, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_3 :
    m4hi_11bb_odBoxOk 5
      ⟨51, 52, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_4 :
    m4hi_11bb_odBoxOk 5
      ⟨104, 105, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_5 :
    m4hi_11bb_odBoxOk 5
      ⟨105, 107, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_6 :
    m4hi_11bb_odBoxOk 5
      ⟨107, 109, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_7 :
    m4hi_11bb_odBoxOk 5
      ⟨109, 111, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_8 :
    m4hi_11bb_odBoxOk 5
      ⟨111, 113, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_9 :
    m4hi_11bb_odBoxOk 5
      ⟨113, 115, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_10 :
    m4hi_11bb_odBoxOk 5
      ⟨115, 117, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_11 :
    m4hi_11bb_odBoxOk 5
      ⟨117, 121, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_12 :
    m4hi_11bb_odBoxOk 5
      ⟨121, 125, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_13 :
    m4hi_11bb_odBoxOk 5
      ⟨125, 129, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_14 :
    m4hi_11bb_odBoxOk 5
      ⟨129, 133, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_15 :
    m4hi_11bb_odBoxOk 5
      ⟨133, 137, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_16 :
    m4hi_11bb_odBoxOk 5
      ⟨137, 145, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_17 :
    m4hi_11bb_odBoxOk 5
      ⟨145, 153, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_18 :
    m4hi_11bb_odBoxOk 5
      ⟨153, 161, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_19 :
    m4hi_11bb_odBoxOk 5
      ⟨161, 169, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_20 :
    m4hi_11bb_odBoxOk 5
      ⟨169, 177, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_21 :
    m4hi_11bb_odBoxOk 5
      ⟨177, 193, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_22 :
    m4hi_11bb_odBoxOk 5
      ⟨193, 209, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_23 :
    m4hi_11bb_odBoxOk 5
      ⟨209, 225, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_24 :
    m4hi_11bb_odBoxOk 5
      ⟨225, 241, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_25 :
    m4hi_11bb_odBoxOk 5
      ⟨241, 257, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_26 :
    m4hi_11bb_odBoxOk 5
      ⟨257, 289, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_27 :
    m4hi_11bb_odBoxOk 5
      ⟨289, 321, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_28 :
    m4hi_11bb_odBoxOk 5
      ⟨321, 353, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_29 :
    m4hi_11bb_odBoxOk 5
      ⟨353, 385, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_30 :
    m4hi_11bb_odBoxOk 5
      ⟨385, 417, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_31 :
    m4hi_11bb_odBoxOk 5
      ⟨417, 449, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_32 :
    m4hi_11bb_odBoxOk 5
      ⟨449, 513, 16, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_33 :
    m4hi_11bb_odBoxOk 5
      ⟨513, 577, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_od5_34 :
    m4hi_11bb_odBoxOk 5
      ⟨577, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_11bb_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11bb_pPos m4hi_11bb_pNeg m4hi_11bb_pPosCol m4hi_11bb_pNegCol
      4068 4072 10145 10160 8000 5
      40 1 6 1 m4hi_11bb_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_od5_34 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
