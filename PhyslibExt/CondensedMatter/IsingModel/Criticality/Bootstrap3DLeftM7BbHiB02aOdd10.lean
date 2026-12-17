/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB02aCore

/-!
# Mixed Odd Chunk 10 for `[0.512,0.5135]x[1.37625,1.378125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..11]` for `m7bbhb_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_02a_od10_0 :
    m7bbhb_02a_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_1 :
    m7bbhb_02a_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_2 :
    m7bbhb_02a_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_3 :
    m7bbhb_02a_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_4 :
    m7bbhb_02a_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_5 :
    m7bbhb_02a_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_6 :
    m7bbhb_02a_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_7 :
    m7bbhb_02a_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_8 :
    m7bbhb_02a_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_9 :
    m7bbhb_02a_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_10 :
    m7bbhb_02a_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_11 :
    m7bbhb_02a_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_12 :
    m7bbhb_02a_odBoxOk 10
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_13 :
    m7bbhb_02a_odBoxOk 10
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_14 :
    m7bbhb_02a_odBoxOk 10
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_15 :
    m7bbhb_02a_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_16 :
    m7bbhb_02a_odBoxOk 10
      ⟨52, 53, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_17 :
    m7bbhb_02a_odBoxOk 10
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_18 :
    m7bbhb_02a_odBoxOk 10
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_19 :
    m7bbhb_02a_odBoxOk 10
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_20 :
    m7bbhb_02a_odBoxOk 10
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_21 :
    m7bbhb_02a_odBoxOk 10
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_22 :
    m7bbhb_02a_odBoxOk 10
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_23 :
    m7bbhb_02a_odBoxOk 10
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_24 :
    m7bbhb_02a_odBoxOk 10
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_25 :
    m7bbhb_02a_odBoxOk 10
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_26 :
    m7bbhb_02a_odBoxOk 10
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_27 :
    m7bbhb_02a_odBoxOk 10
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_28 :
    m7bbhb_02a_odBoxOk 10
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_29 :
    m7bbhb_02a_odBoxOk 10
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_30 :
    m7bbhb_02a_odBoxOk 10
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_31 :
    m7bbhb_02a_odBoxOk 10
      ⟨67, 69, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_32 :
    m7bbhb_02a_odBoxOk 10
      ⟨69, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_33 :
    m7bbhb_02a_odBoxOk 10
      ⟨71, 73, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_34 :
    m7bbhb_02a_odBoxOk 10
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_35 :
    m7bbhb_02a_odBoxOk 10
      ⟨75, 77, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_36 :
    m7bbhb_02a_odBoxOk 10
      ⟨77, 79, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_37 :
    m7bbhb_02a_odBoxOk 10
      ⟨79, 81, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_38 :
    m7bbhb_02a_odBoxOk 10
      ⟨81, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_39 :
    m7bbhb_02a_odBoxOk 10
      ⟨83, 85, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_40 :
    m7bbhb_02a_odBoxOk 10
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_41 :
    m7bbhb_02a_odBoxOk 10
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_42 :
    m7bbhb_02a_odBoxOk 10
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_43 :
    m7bbhb_02a_odBoxOk 10
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_44 :
    m7bbhb_02a_odBoxOk 10
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_45 :
    m7bbhb_02a_odBoxOk 10
      ⟨95, 99, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_46 :
    m7bbhb_02a_odBoxOk 10
      ⟨99, 103, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_47 :
    m7bbhb_02a_odBoxOk 10
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_48 :
    m7bbhb_02a_odBoxOk 10
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_49 :
    m7bbhb_02a_odBoxOk 10
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_50 :
    m7bbhb_02a_odBoxOk 10
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_51 :
    m7bbhb_02a_odBoxOk 10
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_52 :
    m7bbhb_02a_odBoxOk 10
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_53 :
    m7bbhb_02a_odBoxOk 10
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_54 :
    m7bbhb_02a_odBoxOk 10
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_55 :
    m7bbhb_02a_odBoxOk 10
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_56 :
    m7bbhb_02a_odBoxOk 10
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_57 :
    m7bbhb_02a_odBoxOk 10
      ⟨143, 151, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_58 :
    m7bbhb_02a_odBoxOk 10
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_59 :
    m7bbhb_02a_odBoxOk 10
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_60 :
    m7bbhb_02a_odBoxOk 10
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_61 :
    m7bbhb_02a_odBoxOk 10
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od10_62 :
    m7bbhb_02a_odBoxOk 10
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhb_02a_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02a_pPos m7bbhb_02a_pNeg m7bbhb_02a_pPosCol m7bbhb_02a_pNegCol
      4096 4108 11010 11025 8000 10
      48 1 11 1 m7bbhb_02a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od10_62 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbhb_02a_od11_0 :
    m7bbhb_02a_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_1 :
    m7bbhb_02a_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_2 :
    m7bbhb_02a_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_3 :
    m7bbhb_02a_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_4 :
    m7bbhb_02a_odBoxOk 11
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_5 :
    m7bbhb_02a_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_6 :
    m7bbhb_02a_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_7 :
    m7bbhb_02a_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_8 :
    m7bbhb_02a_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_9 :
    m7bbhb_02a_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_10 :
    m7bbhb_02a_odBoxOk 11
      ⟨53, 54, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_11 :
    m7bbhb_02a_odBoxOk 11
      ⟨54, 55, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_12 :
    m7bbhb_02a_odBoxOk 11
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_13 :
    m7bbhb_02a_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_14 :
    m7bbhb_02a_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_15 :
    m7bbhb_02a_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_16 :
    m7bbhb_02a_odBoxOk 11
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_17 :
    m7bbhb_02a_odBoxOk 11
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_18 :
    m7bbhb_02a_odBoxOk 11
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_19 :
    m7bbhb_02a_odBoxOk 11
      ⟨31, 32, 2, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_20 :
    m7bbhb_02a_odBoxOk 11
      ⟨32, 33, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_21 :
    m7bbhb_02a_odBoxOk 11
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_22 :
    m7bbhb_02a_odBoxOk 11
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_23 :
    m7bbhb_02a_odBoxOk 11
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_24 :
    m7bbhb_02a_odBoxOk 11
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_25 :
    m7bbhb_02a_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_26 :
    m7bbhb_02a_odBoxOk 11
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_27 :
    m7bbhb_02a_odBoxOk 11
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_28 :
    m7bbhb_02a_odBoxOk 11
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_29 :
    m7bbhb_02a_odBoxOk 11
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_30 :
    m7bbhb_02a_odBoxOk 11
      ⟨21, 22, 1, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_31 :
    m7bbhb_02a_odBoxOk 11
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_32 :
    m7bbhb_02a_odBoxOk 11
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_33 :
    m7bbhb_02a_odBoxOk 11
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_34 :
    m7bbhb_02a_odBoxOk 11
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_35 :
    m7bbhb_02a_odBoxOk 11
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_36 :
    m7bbhb_02a_odBoxOk 11
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_37 :
    m7bbhb_02a_odBoxOk 11
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_38 :
    m7bbhb_02a_odBoxOk 11
      ⟨29, 30, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_39 :
    m7bbhb_02a_odBoxOk 11
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_40 :
    m7bbhb_02a_odBoxOk 11
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_41 :
    m7bbhb_02a_odBoxOk 11
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_42 :
    m7bbhb_02a_odBoxOk 11
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_43 :
    m7bbhb_02a_odBoxOk 11
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_44 :
    m7bbhb_02a_odBoxOk 11
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_45 :
    m7bbhb_02a_odBoxOk 11
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_46 :
    m7bbhb_02a_odBoxOk 11
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_47 :
    m7bbhb_02a_odBoxOk 11
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od11_48 :
    m7bbhb_02a_odBoxOk 11
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhb_02a_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02a_pPos m7bbhb_02a_pNeg m7bbhb_02a_pPosCol m7bbhb_02a_pNegCol
      4096 4108 11010 11025 8000 11
      48 1 12 1 m7bbhb_02a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od11_48 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
