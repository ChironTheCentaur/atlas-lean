/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P02bbabbCore

/-!
# Mixed Odd Chunk 7 for `[0.516875,0.517]x[1.396625,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t07p_02bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_02bbabb_od7_0 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨64, 65, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_1 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_2 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨66, 67, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_3 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_4 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_5 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_6 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨137, 138, 16, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_7 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_8 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_9 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_10 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨558, 559, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_11 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨559, 560, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_12 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨560, 561, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_13 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨561, 562, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_14 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨562, 563, 64, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_15 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨563, 564, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_16 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_17 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_18 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨283, 284, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_19 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨284, 285, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_20 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_21 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨143, 144, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_22 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨144, 145, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_23 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_24 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_25 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨147, 149, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_26 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨149, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_27 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_28 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_29 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_30 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨157, 159, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_31 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨159, 163, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_32 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨163, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_33 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨167, 171, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_34 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨171, 175, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_35 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨175, 179, 16, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_36 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨179, 183, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_37 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨183, 187, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_38 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨187, 191, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_39 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨191, 195, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_40 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨195, 199, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_41 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨199, 207, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_42 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨207, 215, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_43 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨215, 223, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_44 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨223, 231, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_45 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨231, 239, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_46 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨239, 247, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_47 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨247, 255, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_48 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨255, 263, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_49 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨263, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_50 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_51 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_52 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_53 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_54 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_55 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨311, 319, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_56 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨319, 327, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_57 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨327, 343, 16, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_58 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨343, 359, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_59 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨359, 375, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_60 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨375, 391, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_61 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨391, 407, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_62 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨407, 423, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_63 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨423, 439, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_64 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_65 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨455, 471, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_66 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨471, 487, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_67 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨487, 503, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_68 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨503, 519, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_69 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨519, 535, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_70 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨535, 551, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_71 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨551, 567, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_72 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨567, 599, 16, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_73 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨599, 631, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_74 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨631, 663, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_75 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨663, 695, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_76 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨695, 727, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od7_77 :
    m9t07p_02bbabb_odBoxOk 7
      ⟨727, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 7
      48 1 8 1 m9t07p_02bbabb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od7_77 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
