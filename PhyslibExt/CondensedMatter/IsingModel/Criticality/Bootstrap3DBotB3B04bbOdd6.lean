/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B04bbCore

/-!
# Mixed Odd Chunk 6 for `[0.517,0.5184]x[1.2885,1.29]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b3b_04bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_04bb_od6_0 :
    b3b_04bb_odBoxOk 6
      ⟨224, 225, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_1 :
    b3b_04bb_odBoxOk 6
      ⟨225, 227, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_2 :
    b3b_04bb_odBoxOk 6
      ⟨227, 229, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_3 :
    b3b_04bb_odBoxOk 6
      ⟨229, 230, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_4 :
    b3b_04bb_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_5 :
    b3b_04bb_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_6 :
    b3b_04bb_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_7 :
    b3b_04bb_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_8 :
    b3b_04bb_odBoxOk 6
      ⟨234, 235, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_9 :
    b3b_04bb_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_10 :
    b3b_04bb_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_11 :
    b3b_04bb_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_12 :
    b3b_04bb_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_13 :
    b3b_04bb_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_14 :
    b3b_04bb_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_15 :
    b3b_04bb_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_16 :
    b3b_04bb_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_17 :
    b3b_04bb_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_18 :
    b3b_04bb_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_19 :
    b3b_04bb_odBoxOk 6
      ⟨245, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_20 :
    b3b_04bb_odBoxOk 6
      ⟨247, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_21 :
    b3b_04bb_odBoxOk 6
      ⟨249, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_22 :
    b3b_04bb_odBoxOk 6
      ⟨251, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_23 :
    b3b_04bb_odBoxOk 6
      ⟨253, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_24 :
    b3b_04bb_odBoxOk 6
      ⟨255, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_25 :
    b3b_04bb_odBoxOk 6
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_26 :
    b3b_04bb_odBoxOk 6
      ⟨259, 263, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_27 :
    b3b_04bb_odBoxOk 6
      ⟨263, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_28 :
    b3b_04bb_odBoxOk 6
      ⟨267, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_29 :
    b3b_04bb_odBoxOk 6
      ⟨271, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_30 :
    b3b_04bb_odBoxOk 6
      ⟨275, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_31 :
    b3b_04bb_odBoxOk 6
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_32 :
    b3b_04bb_odBoxOk 6
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_33 :
    b3b_04bb_odBoxOk 6
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_34 :
    b3b_04bb_odBoxOk 6
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_35 :
    b3b_04bb_odBoxOk 6
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_36 :
    b3b_04bb_odBoxOk 6
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_37 :
    b3b_04bb_odBoxOk 6
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_38 :
    b3b_04bb_odBoxOk 6
      ⟨307, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_39 :
    b3b_04bb_odBoxOk 6
      ⟨315, 323, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_40 :
    b3b_04bb_odBoxOk 6
      ⟨323, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_41 :
    b3b_04bb_odBoxOk 6
      ⟨331, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_42 :
    b3b_04bb_odBoxOk 6
      ⟨339, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_43 :
    b3b_04bb_odBoxOk 6
      ⟨347, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_44 :
    b3b_04bb_odBoxOk 6
      ⟨355, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_45 :
    b3b_04bb_odBoxOk 6
      ⟨363, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_46 :
    b3b_04bb_odBoxOk 6
      ⟨371, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_47 :
    b3b_04bb_odBoxOk 6
      ⟨379, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_48 :
    b3b_04bb_odBoxOk 6
      ⟨387, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_49 :
    b3b_04bb_odBoxOk 6
      ⟨395, 403, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_50 :
    b3b_04bb_odBoxOk 6
      ⟨403, 411, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_51 :
    b3b_04bb_odBoxOk 6
      ⟨411, 427, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_52 :
    b3b_04bb_odBoxOk 6
      ⟨427, 443, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_53 :
    b3b_04bb_odBoxOk 6
      ⟨443, 459, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_54 :
    b3b_04bb_odBoxOk 6
      ⟨459, 475, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_55 :
    b3b_04bb_odBoxOk 6
      ⟨475, 491, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_56 :
    b3b_04bb_odBoxOk 6
      ⟨491, 507, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_57 :
    b3b_04bb_odBoxOk 6
      ⟨507, 523, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_58 :
    b3b_04bb_odBoxOk 6
      ⟨523, 539, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_59 :
    b3b_04bb_odBoxOk 6
      ⟨539, 571, 32, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_60 :
    b3b_04bb_odBoxOk 6
      ⟨571, 603, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_61 :
    b3b_04bb_odBoxOk 6
      ⟨603, 635, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_62 :
    b3b_04bb_odBoxOk 6
      ⟨635, 667, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_63 :
    b3b_04bb_odBoxOk 6
      ⟨667, 699, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_64 :
    b3b_04bb_odBoxOk 6
      ⟨699, 731, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_65 :
    b3b_04bb_odBoxOk 6
      ⟨731, 763, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_66 :
    b3b_04bb_odBoxOk 6
      ⟨763, 795, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_67 :
    b3b_04bb_odBoxOk 6
      ⟨795, 859, 32, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_68 :
    b3b_04bb_odBoxOk 6
      ⟨859, 923, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_69 :
    b3b_04bb_odBoxOk 6
      ⟨923, 987, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_70 :
    b3b_04bb_odBoxOk 6
      ⟨987, 1051, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_71 :
    b3b_04bb_odBoxOk 6
      ⟨1051, 1115, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_72 :
    b3b_04bb_odBoxOk 6
      ⟨1115, 1179, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_73 :
    b3b_04bb_odBoxOk 6
      ⟨1179, 1243, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_74 :
    b3b_04bb_odBoxOk 6
      ⟨1243, 1307, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_75 :
    b3b_04bb_odBoxOk 6
      ⟨1307, 1435, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04bb_od6_76 :
    b3b_04bb_odBoxOk 6
      ⟨1435, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b3b_04bb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_04bb_pPos b3b_04bb_pNeg b3b_04bb_pPosCol b3b_04bb_pNegCol
      5170 5184 12885 12900 10000 6
      48 1 7 1 b3b_04bb_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04bb_od6_76 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
