/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A07abCore

/-!
# Mixed Odd Chunk 4 for `[0.517,0.5184]x[1.2435,1.245]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b3a_07ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_07ab_od4_0 :
    b3a_07ab_odBoxOk 4
      ⟨40, 41, 8, 43, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_1 :
    b3a_07ab_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_2 :
    b3a_07ab_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_3 :
    b3a_07ab_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_4 :
    b3a_07ab_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_5 :
    b3a_07ab_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_6 :
    b3a_07ab_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_7 :
    b3a_07ab_odBoxOk 4
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_8 :
    b3a_07ab_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_9 :
    b3a_07ab_odBoxOk 4
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_10 :
    b3a_07ab_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_11 :
    b3a_07ab_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_12 :
    b3a_07ab_odBoxOk 4
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_13 :
    b3a_07ab_odBoxOk 4
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_14 :
    b3a_07ab_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_15 :
    b3a_07ab_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_16 :
    b3a_07ab_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_17 :
    b3a_07ab_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_18 :
    b3a_07ab_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_19 :
    b3a_07ab_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_20 :
    b3a_07ab_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_21 :
    b3a_07ab_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_22 :
    b3a_07ab_odBoxOk 4
      ⟨192, 193, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_23 :
    b3a_07ab_odBoxOk 4
      ⟨193, 194, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_24 :
    b3a_07ab_odBoxOk 4
      ⟨97, 98, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_25 :
    b3a_07ab_odBoxOk 4
      ⟨98, 99, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_26 :
    b3a_07ab_odBoxOk 4
      ⟨99, 100, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_27 :
    b3a_07ab_odBoxOk 4
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_28 :
    b3a_07ab_odBoxOk 4
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_29 :
    b3a_07ab_odBoxOk 4
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_30 :
    b3a_07ab_odBoxOk 4
      ⟨103, 105, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_31 :
    b3a_07ab_odBoxOk 4
      ⟨105, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_32 :
    b3a_07ab_odBoxOk 4
      ⟨107, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_33 :
    b3a_07ab_odBoxOk 4
      ⟨109, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_34 :
    b3a_07ab_odBoxOk 4
      ⟨111, 113, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_35 :
    b3a_07ab_odBoxOk 4
      ⟨113, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_36 :
    b3a_07ab_odBoxOk 4
      ⟨115, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_37 :
    b3a_07ab_odBoxOk 4
      ⟨117, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_38 :
    b3a_07ab_odBoxOk 4
      ⟨119, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_39 :
    b3a_07ab_odBoxOk 4
      ⟨121, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_40 :
    b3a_07ab_odBoxOk 4
      ⟨125, 129, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_41 :
    b3a_07ab_odBoxOk 4
      ⟨129, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_42 :
    b3a_07ab_odBoxOk 4
      ⟨133, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_43 :
    b3a_07ab_odBoxOk 4
      ⟨137, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_44 :
    b3a_07ab_odBoxOk 4
      ⟨141, 145, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_45 :
    b3a_07ab_odBoxOk 4
      ⟨145, 149, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_46 :
    b3a_07ab_odBoxOk 4
      ⟨149, 153, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_47 :
    b3a_07ab_odBoxOk 4
      ⟨153, 157, 16, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_48 :
    b3a_07ab_odBoxOk 4
      ⟨157, 161, 16, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_49 :
    b3a_07ab_odBoxOk 4
      ⟨161, 165, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_50 :
    b3a_07ab_odBoxOk 4
      ⟨165, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_51 :
    b3a_07ab_odBoxOk 4
      ⟨173, 181, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_52 :
    b3a_07ab_odBoxOk 4
      ⟨181, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_53 :
    b3a_07ab_odBoxOk 4
      ⟨189, 197, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_54 :
    b3a_07ab_odBoxOk 4
      ⟨197, 205, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_55 :
    b3a_07ab_odBoxOk 4
      ⟨205, 213, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_56 :
    b3a_07ab_odBoxOk 4
      ⟨213, 221, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_57 :
    b3a_07ab_odBoxOk 4
      ⟨221, 229, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_58 :
    b3a_07ab_odBoxOk 4
      ⟨229, 237, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_59 :
    b3a_07ab_odBoxOk 4
      ⟨237, 245, 16, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_60 :
    b3a_07ab_odBoxOk 4
      ⟨245, 261, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_61 :
    b3a_07ab_odBoxOk 4
      ⟨261, 277, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_62 :
    b3a_07ab_odBoxOk 4
      ⟨277, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_63 :
    b3a_07ab_odBoxOk 4
      ⟨293, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_64 :
    b3a_07ab_odBoxOk 4
      ⟨309, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_65 :
    b3a_07ab_odBoxOk 4
      ⟨325, 341, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_66 :
    b3a_07ab_odBoxOk 4
      ⟨341, 357, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_67 :
    b3a_07ab_odBoxOk 4
      ⟨357, 373, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_68 :
    b3a_07ab_odBoxOk 4
      ⟨373, 389, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_69 :
    b3a_07ab_odBoxOk 4
      ⟨389, 421, 16, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_70 :
    b3a_07ab_odBoxOk 4
      ⟨421, 453, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_71 :
    b3a_07ab_odBoxOk 4
      ⟨453, 485, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_72 :
    b3a_07ab_odBoxOk 4
      ⟨485, 517, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_73 :
    b3a_07ab_odBoxOk 4
      ⟨517, 549, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_74 :
    b3a_07ab_odBoxOk 4
      ⟨549, 581, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_75 :
    b3a_07ab_odBoxOk 4
      ⟨581, 613, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_76 :
    b3a_07ab_odBoxOk 4
      ⟨613, 645, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_77 :
    b3a_07ab_odBoxOk 4
      ⟨645, 677, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_78 :
    b3a_07ab_odBoxOk 4
      ⟨677, 741, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_07ab_od4_79 :
    b3a_07ab_odBoxOk 4
      ⟨741, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_07ab_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_07ab_pPos b3a_07ab_pNeg b3a_07ab_pPosCol b3a_07ab_pNegCol
      5170 5184 12435 12450 10000 4
      48 1 5 1 b3a_07ab_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_07ab_od4_79 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
