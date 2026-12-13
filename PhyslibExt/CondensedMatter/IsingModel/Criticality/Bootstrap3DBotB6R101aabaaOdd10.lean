/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R101aabaaCore

/-!
# Mixed Odd Chunk 10 for `[0.517,0.517088]x[1.39725,1.397375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..10]` for `b6r1_01aabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_01aabaa_od10_0 :
    b6r1_01aabaa_odBoxOk 10
      ⟨88, 89, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_1 :
    b6r1_01aabaa_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_2 :
    b6r1_01aabaa_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_3 :
    b6r1_01aabaa_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_4 :
    b6r1_01aabaa_odBoxOk 10
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_5 :
    b6r1_01aabaa_odBoxOk 10
      ⟨93, 94, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_6 :
    b6r1_01aabaa_odBoxOk 10
      ⟨94, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_7 :
    b6r1_01aabaa_odBoxOk 10
      ⟨95, 96, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_8 :
    b6r1_01aabaa_odBoxOk 10
      ⟨96, 97, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_9 :
    b6r1_01aabaa_odBoxOk 10
      ⟨97, 98, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_10 :
    b6r1_01aabaa_odBoxOk 10
      ⟨98, 99, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_11 :
    b6r1_01aabaa_odBoxOk 10
      ⟨99, 100, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_12 :
    b6r1_01aabaa_odBoxOk 10
      ⟨100, 101, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_13 :
    b6r1_01aabaa_odBoxOk 10
      ⟨101, 102, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_14 :
    b6r1_01aabaa_odBoxOk 10
      ⟨102, 103, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_15 :
    b6r1_01aabaa_odBoxOk 10
      ⟨103, 104, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_16 :
    b6r1_01aabaa_odBoxOk 10
      ⟨104, 105, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_17 :
    b6r1_01aabaa_odBoxOk 10
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_18 :
    b6r1_01aabaa_odBoxOk 10
      ⟨106, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_19 :
    b6r1_01aabaa_odBoxOk 10
      ⟨107, 108, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_20 :
    b6r1_01aabaa_odBoxOk 10
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_21 :
    b6r1_01aabaa_odBoxOk 10
      ⟨109, 110, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_22 :
    b6r1_01aabaa_odBoxOk 10
      ⟨110, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_23 :
    b6r1_01aabaa_odBoxOk 10
      ⟨111, 112, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_24 :
    b6r1_01aabaa_odBoxOk 10
      ⟨112, 113, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_25 :
    b6r1_01aabaa_odBoxOk 10
      ⟨113, 114, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_26 :
    b6r1_01aabaa_odBoxOk 10
      ⟨114, 115, 8, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_27 :
    b6r1_01aabaa_odBoxOk 10
      ⟨115, 116, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_28 :
    b6r1_01aabaa_odBoxOk 10
      ⟨116, 117, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_29 :
    b6r1_01aabaa_odBoxOk 10
      ⟨117, 118, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_30 :
    b6r1_01aabaa_odBoxOk 10
      ⟨118, 119, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_31 :
    b6r1_01aabaa_odBoxOk 10
      ⟨119, 121, 8, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_32 :
    b6r1_01aabaa_odBoxOk 10
      ⟨121, 123, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_33 :
    b6r1_01aabaa_odBoxOk 10
      ⟨123, 125, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_34 :
    b6r1_01aabaa_odBoxOk 10
      ⟨125, 127, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_35 :
    b6r1_01aabaa_odBoxOk 10
      ⟨127, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_36 :
    b6r1_01aabaa_odBoxOk 10
      ⟨129, 131, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_37 :
    b6r1_01aabaa_odBoxOk 10
      ⟨131, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_38 :
    b6r1_01aabaa_odBoxOk 10
      ⟨133, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_39 :
    b6r1_01aabaa_odBoxOk 10
      ⟨135, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_40 :
    b6r1_01aabaa_odBoxOk 10
      ⟨137, 139, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_41 :
    b6r1_01aabaa_odBoxOk 10
      ⟨139, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_42 :
    b6r1_01aabaa_odBoxOk 10
      ⟨141, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_43 :
    b6r1_01aabaa_odBoxOk 10
      ⟨143, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_44 :
    b6r1_01aabaa_odBoxOk 10
      ⟨145, 147, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_45 :
    b6r1_01aabaa_odBoxOk 10
      ⟨147, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_46 :
    b6r1_01aabaa_odBoxOk 10
      ⟨149, 153, 8, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_47 :
    b6r1_01aabaa_odBoxOk 10
      ⟨153, 157, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_48 :
    b6r1_01aabaa_odBoxOk 10
      ⟨157, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_49 :
    b6r1_01aabaa_odBoxOk 10
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_50 :
    b6r1_01aabaa_odBoxOk 10
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_51 :
    b6r1_01aabaa_odBoxOk 10
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_52 :
    b6r1_01aabaa_odBoxOk 10
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_53 :
    b6r1_01aabaa_odBoxOk 10
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_54 :
    b6r1_01aabaa_odBoxOk 10
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_55 :
    b6r1_01aabaa_odBoxOk 10
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_56 :
    b6r1_01aabaa_odBoxOk 10
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_57 :
    b6r1_01aabaa_odBoxOk 10
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_58 :
    b6r1_01aabaa_odBoxOk 10
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_59 :
    b6r1_01aabaa_odBoxOk 10
      ⟨201, 209, 8, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_60 :
    b6r1_01aabaa_odBoxOk 10
      ⟨209, 217, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_61 :
    b6r1_01aabaa_odBoxOk 10
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_62 :
    b6r1_01aabaa_odBoxOk 10
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_63 :
    b6r1_01aabaa_odBoxOk 10
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_64 :
    b6r1_01aabaa_odBoxOk 10
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_65 :
    b6r1_01aabaa_odBoxOk 10
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_66 :
    b6r1_01aabaa_odBoxOk 10
      ⟨257, 265, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_67 :
    b6r1_01aabaa_odBoxOk 10
      ⟨265, 273, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_68 :
    b6r1_01aabaa_odBoxOk 10
      ⟨273, 281, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_69 :
    b6r1_01aabaa_odBoxOk 10
      ⟨281, 289, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_70 :
    b6r1_01aabaa_odBoxOk 10
      ⟨289, 297, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_71 :
    b6r1_01aabaa_odBoxOk 10
      ⟨297, 305, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_72 :
    b6r1_01aabaa_odBoxOk 10
      ⟨305, 313, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_73 :
    b6r1_01aabaa_odBoxOk 10
      ⟨313, 321, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_74 :
    b6r1_01aabaa_odBoxOk 10
      ⟨321, 337, 8, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_75 :
    b6r1_01aabaa_odBoxOk 10
      ⟨337, 353, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_76 :
    b6r1_01aabaa_odBoxOk 10
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aabaa_od10_77 :
    b6r1_01aabaa_odBoxOk 10
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_01aabaa_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aabaa_pPos b6r1_01aabaa_pNeg b6r1_01aabaa_pPosCol b6r1_01aabaa_pNegCol
      41360 41367 111780 111790 80000 10
      48 1 11 1 b6r1_01aabaa_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aabaa_od10_77 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
