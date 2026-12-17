/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17babbCore

/-!
# Mixed Odd Chunk 8 for `[0.512375,0.51275]x[1.28875,1.29]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m7a_17babb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_17babb_od8_0 :
    m7a_17babb_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_1 :
    m7a_17babb_odBoxOk 8
      ⟨73, 74, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_2 :
    m7a_17babb_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_3 :
    m7a_17babb_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_4 :
    m7a_17babb_odBoxOk 8
      ⟨150, 151, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_5 :
    m7a_17babb_odBoxOk 8
      ⟨151, 152, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_6 :
    m7a_17babb_odBoxOk 8
      ⟨152, 153, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_7 :
    m7a_17babb_odBoxOk 8
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_8 :
    m7a_17babb_odBoxOk 8
      ⟨154, 155, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_9 :
    m7a_17babb_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_10 :
    m7a_17babb_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_11 :
    m7a_17babb_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_12 :
    m7a_17babb_odBoxOk 8
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_13 :
    m7a_17babb_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_14 :
    m7a_17babb_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_15 :
    m7a_17babb_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_16 :
    m7a_17babb_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_17 :
    m7a_17babb_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_18 :
    m7a_17babb_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_19 :
    m7a_17babb_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_20 :
    m7a_17babb_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_21 :
    m7a_17babb_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_22 :
    m7a_17babb_odBoxOk 8
      ⟨323, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_23 :
    m7a_17babb_odBoxOk 8
      ⟨325, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_24 :
    m7a_17babb_odBoxOk 8
      ⟨327, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_25 :
    m7a_17babb_odBoxOk 8
      ⟨329, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_26 :
    m7a_17babb_odBoxOk 8
      ⟨331, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_27 :
    m7a_17babb_odBoxOk 8
      ⟨333, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_28 :
    m7a_17babb_odBoxOk 8
      ⟨335, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_29 :
    m7a_17babb_odBoxOk 8
      ⟨337, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_30 :
    m7a_17babb_odBoxOk 8
      ⟨339, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_31 :
    m7a_17babb_odBoxOk 8
      ⟨341, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_32 :
    m7a_17babb_odBoxOk 8
      ⟨345, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_33 :
    m7a_17babb_odBoxOk 8
      ⟨349, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_34 :
    m7a_17babb_odBoxOk 8
      ⟨353, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_35 :
    m7a_17babb_odBoxOk 8
      ⟨357, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_36 :
    m7a_17babb_odBoxOk 8
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_37 :
    m7a_17babb_odBoxOk 8
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_38 :
    m7a_17babb_odBoxOk 8
      ⟨369, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_39 :
    m7a_17babb_odBoxOk 8
      ⟨373, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_40 :
    m7a_17babb_odBoxOk 8
      ⟨377, 385, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_41 :
    m7a_17babb_odBoxOk 8
      ⟨385, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_42 :
    m7a_17babb_odBoxOk 8
      ⟨393, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_43 :
    m7a_17babb_odBoxOk 8
      ⟨401, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_44 :
    m7a_17babb_odBoxOk 8
      ⟨409, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_45 :
    m7a_17babb_odBoxOk 8
      ⟨417, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_46 :
    m7a_17babb_odBoxOk 8
      ⟨425, 433, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_47 :
    m7a_17babb_odBoxOk 8
      ⟨433, 441, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_48 :
    m7a_17babb_odBoxOk 8
      ⟨441, 449, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_49 :
    m7a_17babb_odBoxOk 8
      ⟨449, 457, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_50 :
    m7a_17babb_odBoxOk 8
      ⟨457, 473, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_51 :
    m7a_17babb_odBoxOk 8
      ⟨473, 489, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_52 :
    m7a_17babb_odBoxOk 8
      ⟨489, 505, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_53 :
    m7a_17babb_odBoxOk 8
      ⟨505, 521, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_54 :
    m7a_17babb_odBoxOk 8
      ⟨521, 537, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_55 :
    m7a_17babb_odBoxOk 8
      ⟨537, 553, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_56 :
    m7a_17babb_odBoxOk 8
      ⟨553, 569, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_57 :
    m7a_17babb_odBoxOk 8
      ⟨569, 585, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_58 :
    m7a_17babb_odBoxOk 8
      ⟨585, 601, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_59 :
    m7a_17babb_odBoxOk 8
      ⟨601, 617, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_60 :
    m7a_17babb_odBoxOk 8
      ⟨617, 649, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_61 :
    m7a_17babb_odBoxOk 8
      ⟨649, 681, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_62 :
    m7a_17babb_odBoxOk 8
      ⟨681, 713, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_63 :
    m7a_17babb_odBoxOk 8
      ⟨713, 745, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_64 :
    m7a_17babb_odBoxOk 8
      ⟨745, 777, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_65 :
    m7a_17babb_odBoxOk 8
      ⟨777, 809, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_66 :
    m7a_17babb_odBoxOk 8
      ⟨809, 841, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_67 :
    m7a_17babb_odBoxOk 8
      ⟨841, 873, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_68 :
    m7a_17babb_odBoxOk 8
      ⟨873, 905, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_69 :
    m7a_17babb_odBoxOk 8
      ⟨905, 937, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_70 :
    m7a_17babb_odBoxOk 8
      ⟨937, 1001, 32, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_71 :
    m7a_17babb_odBoxOk 8
      ⟨1001, 1065, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_72 :
    m7a_17babb_odBoxOk 8
      ⟨1065, 1129, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_73 :
    m7a_17babb_odBoxOk 8
      ⟨1129, 1193, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_74 :
    m7a_17babb_odBoxOk 8
      ⟨1193, 1257, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_75 :
    m7a_17babb_odBoxOk 8
      ⟨1257, 1321, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_76 :
    m7a_17babb_odBoxOk 8
      ⟨1321, 1385, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_77 :
    m7a_17babb_odBoxOk 8
      ⟨1385, 1449, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od8_78 :
    m7a_17babb_odBoxOk 8
      ⟨1449, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babb_pPos m7a_17babb_pNeg m7a_17babb_pPosCol m7a_17babb_pNegCol
      4099 4102 10310 10320 8000 8
      48 1 9 1 m7a_17babb_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od8_78 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
