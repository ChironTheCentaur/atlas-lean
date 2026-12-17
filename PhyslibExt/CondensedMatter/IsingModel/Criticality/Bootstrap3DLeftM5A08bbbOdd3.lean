/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbbCore

/-!
# Mixed Odd Chunk 3 for `[0.50975,0.5105]x[1.2375,1.24]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..5]` for `m5a_08bbb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_08bbb_od4_0 :
    m5a_08bbb_odBoxOk 4
      ⟨40, 41, 8, 35, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_1 :
    m5a_08bbb_odBoxOk 4
      ⟨41, 42, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_2 :
    m5a_08bbb_odBoxOk 4
      ⟨42, 43, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_3 :
    m5a_08bbb_odBoxOk 4
      ⟨43, 44, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_4 :
    m5a_08bbb_odBoxOk 4
      ⟨88, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_5 :
    m5a_08bbb_odBoxOk 4
      ⟨89, 90, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_6 :
    m5a_08bbb_odBoxOk 4
      ⟨90, 91, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_7 :
    m5a_08bbb_odBoxOk 4
      ⟨91, 92, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_8 :
    m5a_08bbb_odBoxOk 4
      ⟨92, 93, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_9 :
    m5a_08bbb_odBoxOk 4
      ⟨186, 187, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_10 :
    m5a_08bbb_odBoxOk 4
      ⟨187, 188, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_11 :
    m5a_08bbb_odBoxOk 4
      ⟨188, 189, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_12 :
    m5a_08bbb_odBoxOk 4
      ⟨189, 190, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_13 :
    m5a_08bbb_odBoxOk 4
      ⟨190, 191, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_14 :
    m5a_08bbb_odBoxOk 4
      ⟨191, 192, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_15 :
    m5a_08bbb_odBoxOk 4
      ⟨192, 193, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_16 :
    m5a_08bbb_odBoxOk 4
      ⟨193, 195, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_17 :
    m5a_08bbb_odBoxOk 4
      ⟨195, 197, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_18 :
    m5a_08bbb_odBoxOk 4
      ⟨197, 199, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_19 :
    m5a_08bbb_odBoxOk 4
      ⟨199, 203, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_20 :
    m5a_08bbb_odBoxOk 4
      ⟨203, 207, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_21 :
    m5a_08bbb_odBoxOk 4
      ⟨207, 211, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_22 :
    m5a_08bbb_odBoxOk 4
      ⟨211, 215, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_23 :
    m5a_08bbb_odBoxOk 4
      ⟨215, 223, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_24 :
    m5a_08bbb_odBoxOk 4
      ⟨223, 231, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_25 :
    m5a_08bbb_odBoxOk 4
      ⟨231, 239, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_26 :
    m5a_08bbb_odBoxOk 4
      ⟨239, 247, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_27 :
    m5a_08bbb_odBoxOk 4
      ⟨247, 255, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_28 :
    m5a_08bbb_odBoxOk 4
      ⟨255, 263, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_29 :
    m5a_08bbb_odBoxOk 4
      ⟨263, 279, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_30 :
    m5a_08bbb_odBoxOk 4
      ⟨279, 295, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_31 :
    m5a_08bbb_odBoxOk 4
      ⟨295, 311, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_32 :
    m5a_08bbb_odBoxOk 4
      ⟨311, 327, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_33 :
    m5a_08bbb_odBoxOk 4
      ⟨327, 343, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_34 :
    m5a_08bbb_odBoxOk 4
      ⟨343, 359, 32, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_35 :
    m5a_08bbb_odBoxOk 4
      ⟨359, 375, 32, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_36 :
    m5a_08bbb_odBoxOk 4
      ⟨375, 407, 32, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_37 :
    m5a_08bbb_odBoxOk 4
      ⟨407, 439, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_38 :
    m5a_08bbb_odBoxOk 4
      ⟨439, 471, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_39 :
    m5a_08bbb_odBoxOk 4
      ⟨471, 503, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_40 :
    m5a_08bbb_odBoxOk 4
      ⟨503, 535, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_41 :
    m5a_08bbb_odBoxOk 4
      ⟨535, 567, 32, 24, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_42 :
    m5a_08bbb_odBoxOk 4
      ⟨567, 599, 32, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_43 :
    m5a_08bbb_odBoxOk 4
      ⟨599, 631, 32, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_44 :
    m5a_08bbb_odBoxOk 4
      ⟨631, 695, 32, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_45 :
    m5a_08bbb_odBoxOk 4
      ⟨695, 759, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_46 :
    m5a_08bbb_odBoxOk 4
      ⟨759, 823, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_47 :
    m5a_08bbb_odBoxOk 4
      ⟨823, 887, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_48 :
    m5a_08bbb_odBoxOk 4
      ⟨887, 951, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_49 :
    m5a_08bbb_odBoxOk 4
      ⟨951, 1015, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_50 :
    m5a_08bbb_odBoxOk 4
      ⟨1015, 1079, 32, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_51 :
    m5a_08bbb_odBoxOk 4
      ⟨1079, 1143, 32, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_52 :
    m5a_08bbb_odBoxOk 4
      ⟨1143, 1207, 32, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od4_53 :
    m5a_08bbb_odBoxOk 4
      ⟨1207, 1280, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbb_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbb_pPos m5a_08bbb_pNeg m5a_08bbb_pPosCol m5a_08bbb_pNegCol
      2039 2042 4950 4960 4000 4
      40 1 5 1 m5a_08bbb_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od4_53 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbb_od5_0 :
    m5a_08bbb_odBoxOk 5
      ⟨48, 49, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_1 :
    m5a_08bbb_odBoxOk 5
      ⟨49, 50, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_2 :
    m5a_08bbb_odBoxOk 5
      ⟨50, 51, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_3 :
    m5a_08bbb_odBoxOk 5
      ⟨51, 52, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_4 :
    m5a_08bbb_odBoxOk 5
      ⟨104, 105, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_5 :
    m5a_08bbb_odBoxOk 5
      ⟨105, 107, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_6 :
    m5a_08bbb_odBoxOk 5
      ⟨107, 109, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_7 :
    m5a_08bbb_odBoxOk 5
      ⟨109, 111, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_8 :
    m5a_08bbb_odBoxOk 5
      ⟨111, 113, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_9 :
    m5a_08bbb_odBoxOk 5
      ⟨113, 115, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_10 :
    m5a_08bbb_odBoxOk 5
      ⟨115, 119, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_11 :
    m5a_08bbb_odBoxOk 5
      ⟨119, 123, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_12 :
    m5a_08bbb_odBoxOk 5
      ⟨123, 127, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_13 :
    m5a_08bbb_odBoxOk 5
      ⟨127, 131, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_14 :
    m5a_08bbb_odBoxOk 5
      ⟨131, 135, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_15 :
    m5a_08bbb_odBoxOk 5
      ⟨135, 139, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_16 :
    m5a_08bbb_odBoxOk 5
      ⟨139, 143, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_17 :
    m5a_08bbb_odBoxOk 5
      ⟨143, 147, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_18 :
    m5a_08bbb_odBoxOk 5
      ⟨147, 155, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_19 :
    m5a_08bbb_odBoxOk 5
      ⟨155, 163, 16, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_20 :
    m5a_08bbb_odBoxOk 5
      ⟨163, 171, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_21 :
    m5a_08bbb_odBoxOk 5
      ⟨171, 179, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_22 :
    m5a_08bbb_odBoxOk 5
      ⟨179, 187, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_23 :
    m5a_08bbb_odBoxOk 5
      ⟨187, 195, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_24 :
    m5a_08bbb_odBoxOk 5
      ⟨195, 211, 16, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_25 :
    m5a_08bbb_odBoxOk 5
      ⟨211, 227, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_26 :
    m5a_08bbb_odBoxOk 5
      ⟨227, 243, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_27 :
    m5a_08bbb_odBoxOk 5
      ⟨243, 259, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_28 :
    m5a_08bbb_odBoxOk 5
      ⟨259, 275, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_29 :
    m5a_08bbb_odBoxOk 5
      ⟨275, 291, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_30 :
    m5a_08bbb_odBoxOk 5
      ⟨291, 323, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_31 :
    m5a_08bbb_odBoxOk 5
      ⟨323, 355, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_32 :
    m5a_08bbb_odBoxOk 5
      ⟨355, 387, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_33 :
    m5a_08bbb_odBoxOk 5
      ⟨387, 419, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_34 :
    m5a_08bbb_odBoxOk 5
      ⟨419, 451, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_35 :
    m5a_08bbb_odBoxOk 5
      ⟨451, 483, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_36 :
    m5a_08bbb_odBoxOk 5
      ⟨483, 547, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_37 :
    m5a_08bbb_odBoxOk 5
      ⟨547, 611, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbb_od5_38 :
    m5a_08bbb_odBoxOk 5
      ⟨611, 640, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbb_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbb_pPos m5a_08bbb_pNeg m5a_08bbb_pPosCol m5a_08bbb_pNegCol
      2039 2042 4950 4960 4000 5
      40 1 6 1 m5a_08bbb_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbb_od5_38 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
