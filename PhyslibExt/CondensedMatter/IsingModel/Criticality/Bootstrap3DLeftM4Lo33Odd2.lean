/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo33Core

/-!
# Mixed Odd Chunk 2 for `[0.508,0.509]x[1.1875,1.195]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..4]` for `m4lo_33` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_33_od3_0 :
    m4lo_33_odBoxOk 3
      ⟨64, 65, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_1 :
    m4lo_33_odBoxOk 3
      ⟨65, 66, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_2 :
    m4lo_33_odBoxOk 3
      ⟨66, 67, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_3 :
    m4lo_33_odBoxOk 3
      ⟨67, 68, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_4 :
    m4lo_33_odBoxOk 3
      ⟨68, 69, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_5 :
    m4lo_33_odBoxOk 3
      ⟨69, 70, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_6 :
    m4lo_33_odBoxOk 3
      ⟨70, 71, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_7 :
    m4lo_33_odBoxOk 3
      ⟨71, 72, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_8 :
    m4lo_33_odBoxOk 3
      ⟨144, 145, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_9 :
    m4lo_33_odBoxOk 3
      ⟨145, 146, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_10 :
    m4lo_33_odBoxOk 3
      ⟨146, 147, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_11 :
    m4lo_33_odBoxOk 3
      ⟨147, 149, 32, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_12 :
    m4lo_33_odBoxOk 3
      ⟨149, 151, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_13 :
    m4lo_33_odBoxOk 3
      ⟨151, 153, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_14 :
    m4lo_33_odBoxOk 3
      ⟨153, 155, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_15 :
    m4lo_33_odBoxOk 3
      ⟨155, 157, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_16 :
    m4lo_33_odBoxOk 3
      ⟨157, 159, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_17 :
    m4lo_33_odBoxOk 3
      ⟨159, 161, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_18 :
    m4lo_33_odBoxOk 3
      ⟨161, 165, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_19 :
    m4lo_33_odBoxOk 3
      ⟨165, 169, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_20 :
    m4lo_33_odBoxOk 3
      ⟨169, 173, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_21 :
    m4lo_33_odBoxOk 3
      ⟨173, 177, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_22 :
    m4lo_33_odBoxOk 3
      ⟨177, 181, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_23 :
    m4lo_33_odBoxOk 3
      ⟨181, 185, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_24 :
    m4lo_33_odBoxOk 3
      ⟨185, 193, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_25 :
    m4lo_33_odBoxOk 3
      ⟨193, 201, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_26 :
    m4lo_33_odBoxOk 3
      ⟨201, 209, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_27 :
    m4lo_33_odBoxOk 3
      ⟨209, 217, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_28 :
    m4lo_33_odBoxOk 3
      ⟨217, 225, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_29 :
    m4lo_33_odBoxOk 3
      ⟨225, 233, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_30 :
    m4lo_33_odBoxOk 3
      ⟨233, 249, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_31 :
    m4lo_33_odBoxOk 3
      ⟨249, 265, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_32 :
    m4lo_33_odBoxOk 3
      ⟨265, 281, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_33 :
    m4lo_33_odBoxOk 3
      ⟨281, 297, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_34 :
    m4lo_33_odBoxOk 3
      ⟨297, 313, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_35 :
    m4lo_33_odBoxOk 3
      ⟨313, 345, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_36 :
    m4lo_33_odBoxOk 3
      ⟨345, 377, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_37 :
    m4lo_33_odBoxOk 3
      ⟨377, 409, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_38 :
    m4lo_33_odBoxOk 3
      ⟨409, 441, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_39 :
    m4lo_33_odBoxOk 3
      ⟨441, 473, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_40 :
    m4lo_33_odBoxOk 3
      ⟨473, 505, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_41 :
    m4lo_33_odBoxOk 3
      ⟨505, 569, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_42 :
    m4lo_33_odBoxOk 3
      ⟨569, 633, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_43 :
    m4lo_33_odBoxOk 3
      ⟨633, 697, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_44 :
    m4lo_33_odBoxOk 3
      ⟨697, 761, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_45 :
    m4lo_33_odBoxOk 3
      ⟨761, 825, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_46 :
    m4lo_33_odBoxOk 3
      ⟨825, 889, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_47 :
    m4lo_33_odBoxOk 3
      ⟨889, 1017, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_48 :
    m4lo_33_odBoxOk 3
      ⟨1017, 1145, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_49 :
    m4lo_33_odBoxOk 3
      ⟨1145, 1273, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od3_50 :
    m4lo_33_odBoxOk 3
      ⟨1273, 1280, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_33_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_33_pPos m4lo_33_pNeg m4lo_33_pPosCol m4lo_33_pNegCol
      1016 1018 2375 2390 2000 3
      40 1 4 1 m4lo_33_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od3_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_33_od4_0 :
    m4lo_33_odBoxOk 4
      ⟨20, 21, 4, 35, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_1 :
    m4lo_33_odBoxOk 4
      ⟨42, 43, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_2 :
    m4lo_33_odBoxOk 4
      ⟨43, 44, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_3 :
    m4lo_33_odBoxOk 4
      ⟨44, 45, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_4 :
    m4lo_33_odBoxOk 4
      ⟨45, 46, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_5 :
    m4lo_33_odBoxOk 4
      ⟨46, 47, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_6 :
    m4lo_33_odBoxOk 4
      ⟨94, 95, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_7 :
    m4lo_33_odBoxOk 4
      ⟨95, 96, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_8 :
    m4lo_33_odBoxOk 4
      ⟨96, 97, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_9 :
    m4lo_33_odBoxOk 4
      ⟨97, 99, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_10 :
    m4lo_33_odBoxOk 4
      ⟨99, 101, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_11 :
    m4lo_33_odBoxOk 4
      ⟨101, 103, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_12 :
    m4lo_33_odBoxOk 4
      ⟨103, 105, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_13 :
    m4lo_33_odBoxOk 4
      ⟨105, 107, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_14 :
    m4lo_33_odBoxOk 4
      ⟨107, 111, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_15 :
    m4lo_33_odBoxOk 4
      ⟨111, 115, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_16 :
    m4lo_33_odBoxOk 4
      ⟨115, 119, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_17 :
    m4lo_33_odBoxOk 4
      ⟨119, 123, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_18 :
    m4lo_33_odBoxOk 4
      ⟨123, 127, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_19 :
    m4lo_33_odBoxOk 4
      ⟨127, 131, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_20 :
    m4lo_33_odBoxOk 4
      ⟨131, 139, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_21 :
    m4lo_33_odBoxOk 4
      ⟨139, 147, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_22 :
    m4lo_33_odBoxOk 4
      ⟨147, 155, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_23 :
    m4lo_33_odBoxOk 4
      ⟨155, 163, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_24 :
    m4lo_33_odBoxOk 4
      ⟨163, 171, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_25 :
    m4lo_33_odBoxOk 4
      ⟨171, 179, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_26 :
    m4lo_33_odBoxOk 4
      ⟨179, 187, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_27 :
    m4lo_33_odBoxOk 4
      ⟨187, 195, 16, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_28 :
    m4lo_33_odBoxOk 4
      ⟨195, 211, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_29 :
    m4lo_33_odBoxOk 4
      ⟨211, 227, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_30 :
    m4lo_33_odBoxOk 4
      ⟨227, 243, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_31 :
    m4lo_33_odBoxOk 4
      ⟨243, 259, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_32 :
    m4lo_33_odBoxOk 4
      ⟨259, 275, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_33 :
    m4lo_33_odBoxOk 4
      ⟨275, 291, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_34 :
    m4lo_33_odBoxOk 4
      ⟨291, 307, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_35 :
    m4lo_33_odBoxOk 4
      ⟨307, 323, 16, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_36 :
    m4lo_33_odBoxOk 4
      ⟨323, 339, 16, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_37 :
    m4lo_33_odBoxOk 4
      ⟨339, 371, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_38 :
    m4lo_33_odBoxOk 4
      ⟨371, 403, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_39 :
    m4lo_33_odBoxOk 4
      ⟨403, 435, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_40 :
    m4lo_33_odBoxOk 4
      ⟨435, 467, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_41 :
    m4lo_33_odBoxOk 4
      ⟨467, 499, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_42 :
    m4lo_33_odBoxOk 4
      ⟨499, 531, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_43 :
    m4lo_33_odBoxOk 4
      ⟨531, 563, 16, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_44 :
    m4lo_33_odBoxOk 4
      ⟨563, 595, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_33_od4_45 :
    m4lo_33_odBoxOk 4
      ⟨595, 640, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_33_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_33_pPos m4lo_33_pNeg m4lo_33_pPosCol m4lo_33_pNegCol
      1016 1018 2375 2390 2000 4
      40 1 5 1 m4lo_33_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_33_od4_45 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
