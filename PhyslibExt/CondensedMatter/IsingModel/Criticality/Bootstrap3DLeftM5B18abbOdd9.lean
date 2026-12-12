/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B18abbCore

/-!
# Mixed Odd Chunk 9 for `[0.51125,0.512]x[1.24125,1.2425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `m5b_18abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_18abb_od9_0 :
    m5b_18abb_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_1 :
    m5b_18abb_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_2 :
    m5b_18abb_odBoxOk 9
      ⟨162, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_3 :
    m5b_18abb_odBoxOk 9
      ⟨163, 164, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_4 :
    m5b_18abb_odBoxOk 9
      ⟨164, 165, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_5 :
    m5b_18abb_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_6 :
    m5b_18abb_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_7 :
    m5b_18abb_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_8 :
    m5b_18abb_odBoxOk 9
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_9 :
    m5b_18abb_odBoxOk 9
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_10 :
    m5b_18abb_odBoxOk 9
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_11 :
    m5b_18abb_odBoxOk 9
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_12 :
    m5b_18abb_odBoxOk 9
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_13 :
    m5b_18abb_odBoxOk 9
      ⟨173, 174, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_14 :
    m5b_18abb_odBoxOk 9
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_15 :
    m5b_18abb_odBoxOk 9
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_16 :
    m5b_18abb_odBoxOk 9
      ⟨88, 89, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_17 :
    m5b_18abb_odBoxOk 9
      ⟨89, 90, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_18 :
    m5b_18abb_odBoxOk 9
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_19 :
    m5b_18abb_odBoxOk 9
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_20 :
    m5b_18abb_odBoxOk 9
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_21 :
    m5b_18abb_odBoxOk 9
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_22 :
    m5b_18abb_odBoxOk 9
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_23 :
    m5b_18abb_odBoxOk 9
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_24 :
    m5b_18abb_odBoxOk 9
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_25 :
    m5b_18abb_odBoxOk 9
      ⟨97, 99, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_26 :
    m5b_18abb_odBoxOk 9
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_27 :
    m5b_18abb_odBoxOk 9
      ⟨101, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_28 :
    m5b_18abb_odBoxOk 9
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_29 :
    m5b_18abb_odBoxOk 9
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_30 :
    m5b_18abb_odBoxOk 9
      ⟨107, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_31 :
    m5b_18abb_odBoxOk 9
      ⟨109, 111, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_32 :
    m5b_18abb_odBoxOk 9
      ⟨111, 113, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_33 :
    m5b_18abb_odBoxOk 9
      ⟨113, 115, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_34 :
    m5b_18abb_odBoxOk 9
      ⟨115, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_35 :
    m5b_18abb_odBoxOk 9
      ⟨119, 123, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_36 :
    m5b_18abb_odBoxOk 9
      ⟨123, 127, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_37 :
    m5b_18abb_odBoxOk 9
      ⟨127, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_38 :
    m5b_18abb_odBoxOk 9
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_39 :
    m5b_18abb_odBoxOk 9
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_40 :
    m5b_18abb_odBoxOk 9
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_41 :
    m5b_18abb_odBoxOk 9
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_42 :
    m5b_18abb_odBoxOk 9
      ⟨147, 151, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_43 :
    m5b_18abb_odBoxOk 9
      ⟨151, 155, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_44 :
    m5b_18abb_odBoxOk 9
      ⟨155, 163, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_45 :
    m5b_18abb_odBoxOk 9
      ⟨163, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_46 :
    m5b_18abb_odBoxOk 9
      ⟨171, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_47 :
    m5b_18abb_odBoxOk 9
      ⟨179, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_48 :
    m5b_18abb_odBoxOk 9
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_49 :
    m5b_18abb_odBoxOk 9
      ⟨195, 203, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_50 :
    m5b_18abb_odBoxOk 9
      ⟨203, 211, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_51 :
    m5b_18abb_odBoxOk 9
      ⟨211, 219, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_52 :
    m5b_18abb_odBoxOk 9
      ⟨219, 227, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_53 :
    m5b_18abb_odBoxOk 9
      ⟨227, 235, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_54 :
    m5b_18abb_odBoxOk 9
      ⟨235, 251, 8, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_55 :
    m5b_18abb_odBoxOk 9
      ⟨251, 267, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_56 :
    m5b_18abb_odBoxOk 9
      ⟨267, 283, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_57 :
    m5b_18abb_odBoxOk 9
      ⟨283, 299, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_58 :
    m5b_18abb_odBoxOk 9
      ⟨299, 315, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_59 :
    m5b_18abb_odBoxOk 9
      ⟨315, 331, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_60 :
    m5b_18abb_odBoxOk 9
      ⟨331, 347, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_61 :
    m5b_18abb_odBoxOk 9
      ⟨347, 363, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od9_62 :
    m5b_18abb_odBoxOk 9
      ⟨363, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18abb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18abb_pPos m5b_18abb_pNeg m5b_18abb_pPosCol m5b_18abb_pNegCol
      2045 2048 4965 4970 4000 9
      48 1 10 1 m5b_18abb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od9_62 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_18abb_od10_0 :
    m5b_18abb_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_1 :
    m5b_18abb_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_2 :
    m5b_18abb_odBoxOk 10
      ⟨90, 91, 8, 37, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_3 :
    m5b_18abb_odBoxOk 10
      ⟨91, 92, 8, 37, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_4 :
    m5b_18abb_odBoxOk 10
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_5 :
    m5b_18abb_odBoxOk 10
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_6 :
    m5b_18abb_odBoxOk 10
      ⟨47, 48, 4, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_7 :
    m5b_18abb_odBoxOk 10
      ⟨48, 49, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_8 :
    m5b_18abb_odBoxOk 10
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_9 :
    m5b_18abb_odBoxOk 10
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_10 :
    m5b_18abb_odBoxOk 10
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_11 :
    m5b_18abb_odBoxOk 10
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_12 :
    m5b_18abb_odBoxOk 10
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_13 :
    m5b_18abb_odBoxOk 10
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_14 :
    m5b_18abb_odBoxOk 10
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_15 :
    m5b_18abb_odBoxOk 10
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_16 :
    m5b_18abb_odBoxOk 10
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_17 :
    m5b_18abb_odBoxOk 10
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_18 :
    m5b_18abb_odBoxOk 10
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_19 :
    m5b_18abb_odBoxOk 10
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_20 :
    m5b_18abb_odBoxOk 10
      ⟨61, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_21 :
    m5b_18abb_odBoxOk 10
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_22 :
    m5b_18abb_odBoxOk 10
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_23 :
    m5b_18abb_odBoxOk 10
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_24 :
    m5b_18abb_odBoxOk 10
      ⟨69, 71, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_25 :
    m5b_18abb_odBoxOk 10
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_26 :
    m5b_18abb_odBoxOk 10
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_27 :
    m5b_18abb_odBoxOk 10
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_28 :
    m5b_18abb_odBoxOk 10
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_29 :
    m5b_18abb_odBoxOk 10
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_30 :
    m5b_18abb_odBoxOk 10
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_31 :
    m5b_18abb_odBoxOk 10
      ⟨83, 87, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_32 :
    m5b_18abb_odBoxOk 10
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_33 :
    m5b_18abb_odBoxOk 10
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_34 :
    m5b_18abb_odBoxOk 10
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_35 :
    m5b_18abb_odBoxOk 10
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_36 :
    m5b_18abb_odBoxOk 10
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_37 :
    m5b_18abb_odBoxOk 10
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_38 :
    m5b_18abb_odBoxOk 10
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_39 :
    m5b_18abb_odBoxOk 10
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_40 :
    m5b_18abb_odBoxOk 10
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_41 :
    m5b_18abb_odBoxOk 10
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_42 :
    m5b_18abb_odBoxOk 10
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_43 :
    m5b_18abb_odBoxOk 10
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_44 :
    m5b_18abb_odBoxOk 10
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_45 :
    m5b_18abb_odBoxOk 10
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_46 :
    m5b_18abb_odBoxOk 10
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_47 :
    m5b_18abb_odBoxOk 10
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od10_48 :
    m5b_18abb_odBoxOk 10
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18abb_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18abb_pPos m5b_18abb_pNeg m5b_18abb_pPosCol m5b_18abb_pNegCol
      2045 2048 4965 4970 4000 10
      48 1 11 1 m5b_18abb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od10_48 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
