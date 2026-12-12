/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A19baCore

/-!
# Mixed Odd Chunk 9 for `[0.516,0.517]x[1.2175,1.21875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `m8a_19ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_19ba_od9_0 :
    m8a_19ba_odBoxOk 9
      ⟨80, 81, 8, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_1 :
    m8a_19ba_odBoxOk 9
      ⟨162, 163, 16, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_2 :
    m8a_19ba_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_3 :
    m8a_19ba_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_4 :
    m8a_19ba_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_5 :
    m8a_19ba_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_6 :
    m8a_19ba_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_7 :
    m8a_19ba_odBoxOk 9
      ⟨168, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_8 :
    m8a_19ba_odBoxOk 9
      ⟨169, 170, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_9 :
    m8a_19ba_odBoxOk 9
      ⟨170, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_10 :
    m8a_19ba_odBoxOk 9
      ⟨171, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_11 :
    m8a_19ba_odBoxOk 9
      ⟨173, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_12 :
    m8a_19ba_odBoxOk 9
      ⟨175, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_13 :
    m8a_19ba_odBoxOk 9
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_14 :
    m8a_19ba_odBoxOk 9
      ⟨179, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_15 :
    m8a_19ba_odBoxOk 9
      ⟨181, 183, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_16 :
    m8a_19ba_odBoxOk 9
      ⟨183, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_17 :
    m8a_19ba_odBoxOk 9
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_18 :
    m8a_19ba_odBoxOk 9
      ⟨187, 191, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_19 :
    m8a_19ba_odBoxOk 9
      ⟨191, 195, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_20 :
    m8a_19ba_odBoxOk 9
      ⟨195, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_21 :
    m8a_19ba_odBoxOk 9
      ⟨199, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_22 :
    m8a_19ba_odBoxOk 9
      ⟨203, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_23 :
    m8a_19ba_odBoxOk 9
      ⟨207, 211, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_24 :
    m8a_19ba_odBoxOk 9
      ⟨211, 215, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_25 :
    m8a_19ba_odBoxOk 9
      ⟨215, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_26 :
    m8a_19ba_odBoxOk 9
      ⟨219, 223, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_27 :
    m8a_19ba_odBoxOk 9
      ⟨223, 227, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_28 :
    m8a_19ba_odBoxOk 9
      ⟨227, 231, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_29 :
    m8a_19ba_odBoxOk 9
      ⟨231, 235, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_30 :
    m8a_19ba_odBoxOk 9
      ⟨235, 243, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_31 :
    m8a_19ba_odBoxOk 9
      ⟨243, 251, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_32 :
    m8a_19ba_odBoxOk 9
      ⟨251, 259, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_33 :
    m8a_19ba_odBoxOk 9
      ⟨259, 267, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_34 :
    m8a_19ba_odBoxOk 9
      ⟨267, 275, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_35 :
    m8a_19ba_odBoxOk 9
      ⟨275, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_36 :
    m8a_19ba_odBoxOk 9
      ⟨283, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_37 :
    m8a_19ba_odBoxOk 9
      ⟨291, 299, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_38 :
    m8a_19ba_odBoxOk 9
      ⟨299, 307, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_39 :
    m8a_19ba_odBoxOk 9
      ⟨307, 315, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_40 :
    m8a_19ba_odBoxOk 9
      ⟨315, 323, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_41 :
    m8a_19ba_odBoxOk 9
      ⟨323, 331, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_42 :
    m8a_19ba_odBoxOk 9
      ⟨331, 339, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_43 :
    m8a_19ba_odBoxOk 9
      ⟨339, 347, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_44 :
    m8a_19ba_odBoxOk 9
      ⟨347, 363, 16, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_45 :
    m8a_19ba_odBoxOk 9
      ⟨363, 379, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_46 :
    m8a_19ba_odBoxOk 9
      ⟨379, 395, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_47 :
    m8a_19ba_odBoxOk 9
      ⟨395, 411, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_48 :
    m8a_19ba_odBoxOk 9
      ⟨411, 427, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_49 :
    m8a_19ba_odBoxOk 9
      ⟨427, 443, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_50 :
    m8a_19ba_odBoxOk 9
      ⟨443, 459, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_51 :
    m8a_19ba_odBoxOk 9
      ⟨459, 475, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_52 :
    m8a_19ba_odBoxOk 9
      ⟨475, 491, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_53 :
    m8a_19ba_odBoxOk 9
      ⟨491, 507, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_54 :
    m8a_19ba_odBoxOk 9
      ⟨507, 523, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_55 :
    m8a_19ba_odBoxOk 9
      ⟨523, 539, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_56 :
    m8a_19ba_odBoxOk 9
      ⟨539, 555, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_57 :
    m8a_19ba_odBoxOk 9
      ⟨555, 571, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_58 :
    m8a_19ba_odBoxOk 9
      ⟨571, 603, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_59 :
    m8a_19ba_odBoxOk 9
      ⟨603, 635, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_60 :
    m8a_19ba_odBoxOk 9
      ⟨635, 667, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_61 :
    m8a_19ba_odBoxOk 9
      ⟨667, 699, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_62 :
    m8a_19ba_odBoxOk 9
      ⟨699, 731, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od9_63 :
    m8a_19ba_odBoxOk 9
      ⟨731, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8a_19ba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_19ba_pPos m8a_19ba_pNeg m8a_19ba_pPosCol m8a_19ba_pNegCol
      2064 2068 4870 4875 4000 9
      48 1 10 1 m8a_19ba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od9_63 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_19ba_od10_0 :
    m8a_19ba_odBoxOk 10
      ⟨44, 45, 4, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_1 :
    m8a_19ba_odBoxOk 10
      ⟨45, 46, 4, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_2 :
    m8a_19ba_odBoxOk 10
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_3 :
    m8a_19ba_odBoxOk 10
      ⟨93, 95, 8, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_4 :
    m8a_19ba_odBoxOk 10
      ⟨95, 97, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_5 :
    m8a_19ba_odBoxOk 10
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_6 :
    m8a_19ba_odBoxOk 10
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_7 :
    m8a_19ba_odBoxOk 10
      ⟨101, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_8 :
    m8a_19ba_odBoxOk 10
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_9 :
    m8a_19ba_odBoxOk 10
      ⟨105, 109, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_10 :
    m8a_19ba_odBoxOk 10
      ⟨109, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_11 :
    m8a_19ba_odBoxOk 10
      ⟨113, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_12 :
    m8a_19ba_odBoxOk 10
      ⟨117, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_13 :
    m8a_19ba_odBoxOk 10
      ⟨121, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_14 :
    m8a_19ba_odBoxOk 10
      ⟨125, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_15 :
    m8a_19ba_odBoxOk 10
      ⟨129, 137, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_16 :
    m8a_19ba_odBoxOk 10
      ⟨137, 145, 8, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_17 :
    m8a_19ba_odBoxOk 10
      ⟨145, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_18 :
    m8a_19ba_odBoxOk 10
      ⟨153, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_19 :
    m8a_19ba_odBoxOk 10
      ⟨161, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_20 :
    m8a_19ba_odBoxOk 10
      ⟨169, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_21 :
    m8a_19ba_odBoxOk 10
      ⟨177, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_22 :
    m8a_19ba_odBoxOk 10
      ⟨185, 201, 8, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_23 :
    m8a_19ba_odBoxOk 10
      ⟨201, 217, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_24 :
    m8a_19ba_odBoxOk 10
      ⟨217, 233, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_25 :
    m8a_19ba_odBoxOk 10
      ⟨233, 249, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_26 :
    m8a_19ba_odBoxOk 10
      ⟨249, 265, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_27 :
    m8a_19ba_odBoxOk 10
      ⟨265, 281, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_28 :
    m8a_19ba_odBoxOk 10
      ⟨281, 297, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_29 :
    m8a_19ba_odBoxOk 10
      ⟨297, 329, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_30 :
    m8a_19ba_odBoxOk 10
      ⟨329, 361, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od10_31 :
    m8a_19ba_odBoxOk 10
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8a_19ba_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_19ba_pPos m8a_19ba_pNeg m8a_19ba_pPosCol m8a_19ba_pNegCol
      2064 2068 4870 4875 4000 10
      48 1 11 1 m8a_19ba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od10_31 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
