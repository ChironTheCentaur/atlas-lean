/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Odd Chunk 10 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..11]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_od10_0 :
    sms3_00_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_1 :
    sms3_00_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_2 :
    sms3_00_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_3 :
    sms3_00_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_4 :
    sms3_00_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_5 :
    sms3_00_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_6 :
    sms3_00_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_7 :
    sms3_00_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_8 :
    sms3_00_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_9 :
    sms3_00_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_10 :
    sms3_00_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_11 :
    sms3_00_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_12 :
    sms3_00_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_13 :
    sms3_00_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_14 :
    sms3_00_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_15 :
    sms3_00_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_16 :
    sms3_00_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_17 :
    sms3_00_odBoxOk 10
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_18 :
    sms3_00_odBoxOk 10
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_19 :
    sms3_00_odBoxOk 10
      ⟨107, 109, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_20 :
    sms3_00_odBoxOk 10
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_21 :
    sms3_00_odBoxOk 10
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_22 :
    sms3_00_odBoxOk 10
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_23 :
    sms3_00_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_24 :
    sms3_00_odBoxOk 10
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_25 :
    sms3_00_odBoxOk 10
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_26 :
    sms3_00_odBoxOk 10
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_27 :
    sms3_00_odBoxOk 10
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_28 :
    sms3_00_odBoxOk 10
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_29 :
    sms3_00_odBoxOk 10
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_30 :
    sms3_00_odBoxOk 10
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_31 :
    sms3_00_odBoxOk 10
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_32 :
    sms3_00_odBoxOk 10
      ⟨133, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_33 :
    sms3_00_odBoxOk 10
      ⟨135, 137, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_34 :
    sms3_00_odBoxOk 10
      ⟨137, 141, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_35 :
    sms3_00_odBoxOk 10
      ⟨141, 145, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_36 :
    sms3_00_odBoxOk 10
      ⟨145, 149, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_37 :
    sms3_00_odBoxOk 10
      ⟨149, 153, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_38 :
    sms3_00_odBoxOk 10
      ⟨153, 157, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_39 :
    sms3_00_odBoxOk 10
      ⟨157, 161, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_40 :
    sms3_00_odBoxOk 10
      ⟨161, 165, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_41 :
    sms3_00_odBoxOk 10
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_42 :
    sms3_00_odBoxOk 10
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_43 :
    sms3_00_odBoxOk 10
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_44 :
    sms3_00_odBoxOk 10
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_45 :
    sms3_00_odBoxOk 10
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_46 :
    sms3_00_odBoxOk 10
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_47 :
    sms3_00_odBoxOk 10
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_48 :
    sms3_00_odBoxOk 10
      ⟨193, 201, 8, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_49 :
    sms3_00_odBoxOk 10
      ⟨201, 209, 8, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_50 :
    sms3_00_odBoxOk 10
      ⟨209, 217, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_51 :
    sms3_00_odBoxOk 10
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_52 :
    sms3_00_odBoxOk 10
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_53 :
    sms3_00_odBoxOk 10
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_54 :
    sms3_00_odBoxOk 10
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_55 :
    sms3_00_odBoxOk 10
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_56 :
    sms3_00_odBoxOk 10
      ⟨257, 265, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_57 :
    sms3_00_odBoxOk 10
      ⟨265, 273, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_58 :
    sms3_00_odBoxOk 10
      ⟨273, 281, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_59 :
    sms3_00_odBoxOk 10
      ⟨281, 289, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_60 :
    sms3_00_odBoxOk 10
      ⟨289, 297, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_61 :
    sms3_00_odBoxOk 10
      ⟨297, 305, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_62 :
    sms3_00_odBoxOk 10
      ⟨305, 321, 8, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_63 :
    sms3_00_odBoxOk 10
      ⟨321, 337, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_64 :
    sms3_00_odBoxOk 10
      ⟨337, 353, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_65 :
    sms3_00_odBoxOk 10
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od10_66 :
    sms3_00_odBoxOk 10
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 10
      48 1 11 1 sms3_00_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od10_66 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms3_00_od11_0 :
    sms3_00_odBoxOk 11
      ⟨96, 97, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_1 :
    sms3_00_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_2 :
    sms3_00_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_3 :
    sms3_00_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_4 :
    sms3_00_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_5 :
    sms3_00_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_6 :
    sms3_00_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_7 :
    sms3_00_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_8 :
    sms3_00_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_9 :
    sms3_00_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_10 :
    sms3_00_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_11 :
    sms3_00_odBoxOk 11
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_12 :
    sms3_00_odBoxOk 11
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_13 :
    sms3_00_odBoxOk 11
      ⟨109, 111, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_14 :
    sms3_00_odBoxOk 11
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_15 :
    sms3_00_odBoxOk 11
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_16 :
    sms3_00_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_17 :
    sms3_00_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_18 :
    sms3_00_odBoxOk 11
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_19 :
    sms3_00_odBoxOk 11
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_20 :
    sms3_00_odBoxOk 11
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_21 :
    sms3_00_odBoxOk 11
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_22 :
    sms3_00_odBoxOk 11
      ⟨127, 129, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_23 :
    sms3_00_odBoxOk 11
      ⟨129, 133, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_24 :
    sms3_00_odBoxOk 11
      ⟨133, 137, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_25 :
    sms3_00_odBoxOk 11
      ⟨137, 141, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_26 :
    sms3_00_odBoxOk 11
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_27 :
    sms3_00_odBoxOk 11
      ⟨145, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_28 :
    sms3_00_odBoxOk 11
      ⟨149, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_29 :
    sms3_00_odBoxOk 11
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_30 :
    sms3_00_odBoxOk 11
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_31 :
    sms3_00_odBoxOk 11
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_32 :
    sms3_00_odBoxOk 11
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_33 :
    sms3_00_odBoxOk 11
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_34 :
    sms3_00_odBoxOk 11
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_35 :
    sms3_00_odBoxOk 11
      ⟨177, 181, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_36 :
    sms3_00_odBoxOk 11
      ⟨181, 189, 8, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_37 :
    sms3_00_odBoxOk 11
      ⟨189, 197, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_38 :
    sms3_00_odBoxOk 11
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_39 :
    sms3_00_odBoxOk 11
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_40 :
    sms3_00_odBoxOk 11
      ⟨213, 221, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_41 :
    sms3_00_odBoxOk 11
      ⟨221, 229, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_42 :
    sms3_00_odBoxOk 11
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_43 :
    sms3_00_odBoxOk 11
      ⟨237, 245, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_44 :
    sms3_00_odBoxOk 11
      ⟨245, 253, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_45 :
    sms3_00_odBoxOk 11
      ⟨253, 261, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_46 :
    sms3_00_odBoxOk 11
      ⟨261, 269, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_47 :
    sms3_00_odBoxOk 11
      ⟨269, 277, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_48 :
    sms3_00_odBoxOk 11
      ⟨277, 293, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_49 :
    sms3_00_odBoxOk 11
      ⟨293, 309, 8, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_50 :
    sms3_00_odBoxOk 11
      ⟨309, 325, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_51 :
    sms3_00_odBoxOk 11
      ⟨325, 341, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_52 :
    sms3_00_odBoxOk 11
      ⟨341, 357, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_53 :
    sms3_00_odBoxOk 11
      ⟨714, 741, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od11_54 :
    sms3_00_odBoxOk 11
      ⟨741, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem sms3_00_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 11
      48 1 12 1 sms3_00_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od11_54 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
