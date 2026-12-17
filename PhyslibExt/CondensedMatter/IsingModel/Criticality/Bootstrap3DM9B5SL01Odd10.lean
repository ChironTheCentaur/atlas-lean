/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9B5SL01Core

/-!
# Mixed Odd Chunk 10 for `[0.5165,0.51675]x[1.378203,1.378906]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..11]` for `m9b5sl_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9b5sl_01_od10_0 :
    m9b5sl_01_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_1 :
    m9b5sl_01_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_2 :
    m9b5sl_01_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_3 :
    m9b5sl_01_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_4 :
    m9b5sl_01_odBoxOk 10
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_5 :
    m9b5sl_01_odBoxOk 10
      ⟨93, 94, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_6 :
    m9b5sl_01_odBoxOk 10
      ⟨94, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_7 :
    m9b5sl_01_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_8 :
    m9b5sl_01_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_9 :
    m9b5sl_01_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_10 :
    m9b5sl_01_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_11 :
    m9b5sl_01_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_12 :
    m9b5sl_01_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_13 :
    m9b5sl_01_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_14 :
    m9b5sl_01_odBoxOk 10
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_15 :
    m9b5sl_01_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_16 :
    m9b5sl_01_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_17 :
    m9b5sl_01_odBoxOk 10
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_18 :
    m9b5sl_01_odBoxOk 10
      ⟨53, 54, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_19 :
    m9b5sl_01_odBoxOk 10
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_20 :
    m9b5sl_01_odBoxOk 10
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_21 :
    m9b5sl_01_odBoxOk 10
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_22 :
    m9b5sl_01_odBoxOk 10
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_23 :
    m9b5sl_01_odBoxOk 10
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_24 :
    m9b5sl_01_odBoxOk 10
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_25 :
    m9b5sl_01_odBoxOk 10
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_26 :
    m9b5sl_01_odBoxOk 10
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_27 :
    m9b5sl_01_odBoxOk 10
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_28 :
    m9b5sl_01_odBoxOk 10
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_29 :
    m9b5sl_01_odBoxOk 10
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_30 :
    m9b5sl_01_odBoxOk 10
      ⟨65, 66, 4, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_31 :
    m9b5sl_01_odBoxOk 10
      ⟨66, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_32 :
    m9b5sl_01_odBoxOk 10
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_33 :
    m9b5sl_01_odBoxOk 10
      ⟨68, 69, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_34 :
    m9b5sl_01_odBoxOk 10
      ⟨69, 71, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_35 :
    m9b5sl_01_odBoxOk 10
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_36 :
    m9b5sl_01_odBoxOk 10
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_37 :
    m9b5sl_01_odBoxOk 10
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_38 :
    m9b5sl_01_odBoxOk 10
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_39 :
    m9b5sl_01_odBoxOk 10
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_40 :
    m9b5sl_01_odBoxOk 10
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_41 :
    m9b5sl_01_odBoxOk 10
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_42 :
    m9b5sl_01_odBoxOk 10
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_43 :
    m9b5sl_01_odBoxOk 10
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_44 :
    m9b5sl_01_odBoxOk 10
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_45 :
    m9b5sl_01_odBoxOk 10
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_46 :
    m9b5sl_01_odBoxOk 10
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_47 :
    m9b5sl_01_odBoxOk 10
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_48 :
    m9b5sl_01_odBoxOk 10
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_49 :
    m9b5sl_01_odBoxOk 10
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_50 :
    m9b5sl_01_odBoxOk 10
      ⟨101, 103, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_51 :
    m9b5sl_01_odBoxOk 10
      ⟨103, 107, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_52 :
    m9b5sl_01_odBoxOk 10
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_53 :
    m9b5sl_01_odBoxOk 10
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_54 :
    m9b5sl_01_odBoxOk 10
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_55 :
    m9b5sl_01_odBoxOk 10
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_56 :
    m9b5sl_01_odBoxOk 10
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_57 :
    m9b5sl_01_odBoxOk 10
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_58 :
    m9b5sl_01_odBoxOk 10
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_59 :
    m9b5sl_01_odBoxOk 10
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_60 :
    m9b5sl_01_odBoxOk 10
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_61 :
    m9b5sl_01_odBoxOk 10
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_62 :
    m9b5sl_01_odBoxOk 10
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_63 :
    m9b5sl_01_odBoxOk 10
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_64 :
    m9b5sl_01_odBoxOk 10
      ⟨155, 159, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_65 :
    m9b5sl_01_odBoxOk 10
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_66 :
    m9b5sl_01_odBoxOk 10
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_67 :
    m9b5sl_01_odBoxOk 10
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_68 :
    m9b5sl_01_odBoxOk 10
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od10_69 :
    m9b5sl_01_odBoxOk 10
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9b5sl_01_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_01_pPos m9b5sl_01_pNeg m9b5sl_01_pPosCol m9b5sl_01_pNegCol
      33056 33072 88205 88250 64000 10
      48 1 11 1 m9b5sl_01_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od10_69 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9b5sl_01_od11_0 :
    m9b5sl_01_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_1 :
    m9b5sl_01_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_2 :
    m9b5sl_01_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_3 :
    m9b5sl_01_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_4 :
    m9b5sl_01_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_5 :
    m9b5sl_01_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_6 :
    m9b5sl_01_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_7 :
    m9b5sl_01_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_8 :
    m9b5sl_01_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_9 :
    m9b5sl_01_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_10 :
    m9b5sl_01_odBoxOk 11
      ⟨53, 54, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_11 :
    m9b5sl_01_odBoxOk 11
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_12 :
    m9b5sl_01_odBoxOk 11
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_13 :
    m9b5sl_01_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_14 :
    m9b5sl_01_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_15 :
    m9b5sl_01_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_16 :
    m9b5sl_01_odBoxOk 11
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_17 :
    m9b5sl_01_odBoxOk 11
      ⟨60, 61, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_18 :
    m9b5sl_01_odBoxOk 11
      ⟨61, 62, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_19 :
    m9b5sl_01_odBoxOk 11
      ⟨31, 32, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_20 :
    m9b5sl_01_odBoxOk 11
      ⟨32, 33, 2, 32, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_21 :
    m9b5sl_01_odBoxOk 11
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_22 :
    m9b5sl_01_odBoxOk 11
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_23 :
    m9b5sl_01_odBoxOk 11
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_24 :
    m9b5sl_01_odBoxOk 11
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_25 :
    m9b5sl_01_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_26 :
    m9b5sl_01_odBoxOk 11
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_27 :
    m9b5sl_01_odBoxOk 11
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_28 :
    m9b5sl_01_odBoxOk 11
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_29 :
    m9b5sl_01_odBoxOk 11
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_30 :
    m9b5sl_01_odBoxOk 11
      ⟨21, 22, 1, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_31 :
    m9b5sl_01_odBoxOk 11
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_32 :
    m9b5sl_01_odBoxOk 11
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_33 :
    m9b5sl_01_odBoxOk 11
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_34 :
    m9b5sl_01_odBoxOk 11
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_35 :
    m9b5sl_01_odBoxOk 11
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_36 :
    m9b5sl_01_odBoxOk 11
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_37 :
    m9b5sl_01_odBoxOk 11
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_38 :
    m9b5sl_01_odBoxOk 11
      ⟨29, 30, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_39 :
    m9b5sl_01_odBoxOk 11
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_40 :
    m9b5sl_01_odBoxOk 11
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_41 :
    m9b5sl_01_odBoxOk 11
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_42 :
    m9b5sl_01_odBoxOk 11
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_43 :
    m9b5sl_01_odBoxOk 11
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_44 :
    m9b5sl_01_odBoxOk 11
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_45 :
    m9b5sl_01_odBoxOk 11
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_46 :
    m9b5sl_01_odBoxOk 11
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_47 :
    m9b5sl_01_odBoxOk 11
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_01_od11_48 :
    m9b5sl_01_odBoxOk 11
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9b5sl_01_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_01_pPos m9b5sl_01_pNeg m9b5sl_01_pPosCol m9b5sl_01_pNegCol
      33056 33072 88205 88250 64000 11
      48 1 12 1 m9b5sl_01_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_01_od11_48 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
