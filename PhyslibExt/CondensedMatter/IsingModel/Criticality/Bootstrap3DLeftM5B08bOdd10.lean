/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B08bCore

/-!
# Mixed Odd Chunk 10 for `[0.509,0.5105]x[1.2825,1.285]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..11]` for `m5b_08b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_08b_od10_0 :
    m5b_08b_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_1 :
    m5b_08b_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_2 :
    m5b_08b_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_3 :
    m5b_08b_odBoxOk 10
      ⟨91, 92, 8, 37, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_4 :
    m5b_08b_odBoxOk 10
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_5 :
    m5b_08b_odBoxOk 10
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_6 :
    m5b_08b_odBoxOk 10
      ⟨47, 48, 4, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_7 :
    m5b_08b_odBoxOk 10
      ⟨48, 49, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_8 :
    m5b_08b_odBoxOk 10
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_9 :
    m5b_08b_odBoxOk 10
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_10 :
    m5b_08b_odBoxOk 10
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_11 :
    m5b_08b_odBoxOk 10
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_12 :
    m5b_08b_odBoxOk 10
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_13 :
    m5b_08b_odBoxOk 10
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_14 :
    m5b_08b_odBoxOk 10
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_15 :
    m5b_08b_odBoxOk 10
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_16 :
    m5b_08b_odBoxOk 10
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_17 :
    m5b_08b_odBoxOk 10
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_18 :
    m5b_08b_odBoxOk 10
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_19 :
    m5b_08b_odBoxOk 10
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_20 :
    m5b_08b_odBoxOk 10
      ⟨61, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_21 :
    m5b_08b_odBoxOk 10
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_22 :
    m5b_08b_odBoxOk 10
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_23 :
    m5b_08b_odBoxOk 10
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_24 :
    m5b_08b_odBoxOk 10
      ⟨69, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_25 :
    m5b_08b_odBoxOk 10
      ⟨71, 73, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_26 :
    m5b_08b_odBoxOk 10
      ⟨73, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_27 :
    m5b_08b_odBoxOk 10
      ⟨75, 77, 4, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_28 :
    m5b_08b_odBoxOk 10
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_29 :
    m5b_08b_odBoxOk 10
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_30 :
    m5b_08b_odBoxOk 10
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_31 :
    m5b_08b_odBoxOk 10
      ⟨83, 87, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_32 :
    m5b_08b_odBoxOk 10
      ⟨87, 91, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_33 :
    m5b_08b_odBoxOk 10
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_34 :
    m5b_08b_odBoxOk 10
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_35 :
    m5b_08b_odBoxOk 10
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_36 :
    m5b_08b_odBoxOk 10
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_37 :
    m5b_08b_odBoxOk 10
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_38 :
    m5b_08b_odBoxOk 10
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_39 :
    m5b_08b_odBoxOk 10
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_40 :
    m5b_08b_odBoxOk 10
      ⟨119, 127, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_41 :
    m5b_08b_odBoxOk 10
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_42 :
    m5b_08b_odBoxOk 10
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_43 :
    m5b_08b_odBoxOk 10
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_44 :
    m5b_08b_odBoxOk 10
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_45 :
    m5b_08b_odBoxOk 10
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_46 :
    m5b_08b_odBoxOk 10
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_47 :
    m5b_08b_odBoxOk 10
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od10_48 :
    m5b_08b_odBoxOk 10
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_08b_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_08b_pPos m5b_08b_pNeg m5b_08b_pPosCol m5b_08b_pNegCol
      1018 1021 2565 2570 2000 10
      48 1 11 1 m5b_08b_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od10_48 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_08b_od11_0 :
    m5b_08b_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_1 :
    m5b_08b_odBoxOk 11
      ⟨98, 99, 8, 36, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_2 :
    m5b_08b_odBoxOk 11
      ⟨99, 100, 8, 36, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_3 :
    m5b_08b_odBoxOk 11
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_4 :
    m5b_08b_odBoxOk 11
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_5 :
    m5b_08b_odBoxOk 11
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_6 :
    m5b_08b_odBoxOk 11
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_7 :
    m5b_08b_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_8 :
    m5b_08b_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_9 :
    m5b_08b_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_10 :
    m5b_08b_odBoxOk 11
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_11 :
    m5b_08b_odBoxOk 11
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_12 :
    m5b_08b_odBoxOk 11
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_13 :
    m5b_08b_odBoxOk 11
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_14 :
    m5b_08b_odBoxOk 11
      ⟨111, 113, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_15 :
    m5b_08b_odBoxOk 11
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_16 :
    m5b_08b_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_17 :
    m5b_08b_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_18 :
    m5b_08b_odBoxOk 11
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_19 :
    m5b_08b_odBoxOk 11
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_20 :
    m5b_08b_odBoxOk 11
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_21 :
    m5b_08b_odBoxOk 11
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_22 :
    m5b_08b_odBoxOk 11
      ⟨127, 131, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_23 :
    m5b_08b_odBoxOk 11
      ⟨131, 135, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_24 :
    m5b_08b_odBoxOk 11
      ⟨135, 139, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_25 :
    m5b_08b_odBoxOk 11
      ⟨139, 143, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_26 :
    m5b_08b_odBoxOk 11
      ⟨143, 147, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_27 :
    m5b_08b_odBoxOk 11
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_28 :
    m5b_08b_odBoxOk 11
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_29 :
    m5b_08b_odBoxOk 11
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_30 :
    m5b_08b_odBoxOk 11
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_31 :
    m5b_08b_odBoxOk 11
      ⟨163, 171, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_32 :
    m5b_08b_odBoxOk 11
      ⟨171, 179, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_33 :
    m5b_08b_odBoxOk 11
      ⟨179, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_34 :
    m5b_08b_odBoxOk 11
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_35 :
    m5b_08b_odBoxOk 11
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_36 :
    m5b_08b_odBoxOk 11
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_37 :
    m5b_08b_odBoxOk 11
      ⟨211, 219, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_38 :
    m5b_08b_odBoxOk 11
      ⟨219, 227, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_39 :
    m5b_08b_odBoxOk 11
      ⟨227, 235, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_40 :
    m5b_08b_odBoxOk 11
      ⟨235, 243, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_41 :
    m5b_08b_odBoxOk 11
      ⟨243, 259, 8, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_42 :
    m5b_08b_odBoxOk 11
      ⟨259, 275, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_43 :
    m5b_08b_odBoxOk 11
      ⟨275, 291, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_44 :
    m5b_08b_odBoxOk 11
      ⟨291, 307, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_45 :
    m5b_08b_odBoxOk 11
      ⟨307, 323, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_46 :
    m5b_08b_odBoxOk 11
      ⟨323, 339, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_47 :
    m5b_08b_odBoxOk 11
      ⟨339, 355, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_48 :
    m5b_08b_odBoxOk 11
      ⟨710, 739, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_08b_od11_49 :
    m5b_08b_odBoxOk 11
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5b_08b_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_08b_pPos m5b_08b_pNeg m5b_08b_pPosCol m5b_08b_pNegCol
      1018 1021 2565 2570 2000 11
      48 1 12 1 m5b_08b_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_08b_od11_49 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
