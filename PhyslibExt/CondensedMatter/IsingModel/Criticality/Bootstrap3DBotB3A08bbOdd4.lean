/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A08bbCore

/-!
# Mixed Odd Chunk 4 for `[0.517,0.5184]x[1.2525,1.254]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b3a_08bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_08bb_od4_0 :
    b3a_08bb_odBoxOk 4
      ⟨40, 41, 8, 43, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_1 :
    b3a_08bb_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_2 :
    b3a_08bb_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_3 :
    b3a_08bb_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_4 :
    b3a_08bb_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_5 :
    b3a_08bb_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_6 :
    b3a_08bb_odBoxOk 4
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_7 :
    b3a_08bb_odBoxOk 4
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_8 :
    b3a_08bb_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_9 :
    b3a_08bb_odBoxOk 4
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_10 :
    b3a_08bb_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_11 :
    b3a_08bb_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_12 :
    b3a_08bb_odBoxOk 4
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_13 :
    b3a_08bb_odBoxOk 4
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_14 :
    b3a_08bb_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_15 :
    b3a_08bb_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_16 :
    b3a_08bb_odBoxOk 4
      ⟨186, 187, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_17 :
    b3a_08bb_odBoxOk 4
      ⟨187, 188, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_18 :
    b3a_08bb_odBoxOk 4
      ⟨188, 189, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_19 :
    b3a_08bb_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_20 :
    b3a_08bb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_21 :
    b3a_08bb_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_22 :
    b3a_08bb_odBoxOk 4
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_23 :
    b3a_08bb_odBoxOk 4
      ⟨193, 194, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_24 :
    b3a_08bb_odBoxOk 4
      ⟨194, 195, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_25 :
    b3a_08bb_odBoxOk 4
      ⟨195, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_26 :
    b3a_08bb_odBoxOk 4
      ⟨197, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_27 :
    b3a_08bb_odBoxOk 4
      ⟨199, 201, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_28 :
    b3a_08bb_odBoxOk 4
      ⟨201, 203, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_29 :
    b3a_08bb_odBoxOk 4
      ⟨203, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_30 :
    b3a_08bb_odBoxOk 4
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_31 :
    b3a_08bb_odBoxOk 4
      ⟨207, 211, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_32 :
    b3a_08bb_odBoxOk 4
      ⟨211, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_33 :
    b3a_08bb_odBoxOk 4
      ⟨215, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_34 :
    b3a_08bb_odBoxOk 4
      ⟨219, 223, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_35 :
    b3a_08bb_odBoxOk 4
      ⟨223, 227, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_36 :
    b3a_08bb_odBoxOk 4
      ⟨227, 231, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_37 :
    b3a_08bb_odBoxOk 4
      ⟨231, 235, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_38 :
    b3a_08bb_odBoxOk 4
      ⟨235, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_39 :
    b3a_08bb_odBoxOk 4
      ⟨239, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_40 :
    b3a_08bb_odBoxOk 4
      ⟨243, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_41 :
    b3a_08bb_odBoxOk 4
      ⟨251, 259, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_42 :
    b3a_08bb_odBoxOk 4
      ⟨259, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_43 :
    b3a_08bb_odBoxOk 4
      ⟨267, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_44 :
    b3a_08bb_odBoxOk 4
      ⟨275, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_45 :
    b3a_08bb_odBoxOk 4
      ⟨283, 291, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_46 :
    b3a_08bb_odBoxOk 4
      ⟨291, 299, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_47 :
    b3a_08bb_odBoxOk 4
      ⟨299, 307, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_48 :
    b3a_08bb_odBoxOk 4
      ⟨307, 315, 32, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_49 :
    b3a_08bb_odBoxOk 4
      ⟨315, 323, 32, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_50 :
    b3a_08bb_odBoxOk 4
      ⟨323, 331, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_51 :
    b3a_08bb_odBoxOk 4
      ⟨331, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_52 :
    b3a_08bb_odBoxOk 4
      ⟨347, 363, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_53 :
    b3a_08bb_odBoxOk 4
      ⟨363, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_54 :
    b3a_08bb_odBoxOk 4
      ⟨379, 395, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_55 :
    b3a_08bb_odBoxOk 4
      ⟨395, 411, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_56 :
    b3a_08bb_odBoxOk 4
      ⟨411, 427, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_57 :
    b3a_08bb_odBoxOk 4
      ⟨427, 443, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_58 :
    b3a_08bb_odBoxOk 4
      ⟨443, 459, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_59 :
    b3a_08bb_odBoxOk 4
      ⟨459, 475, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_60 :
    b3a_08bb_odBoxOk 4
      ⟨475, 491, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_61 :
    b3a_08bb_odBoxOk 4
      ⟨491, 523, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_62 :
    b3a_08bb_odBoxOk 4
      ⟨523, 555, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_63 :
    b3a_08bb_odBoxOk 4
      ⟨555, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_64 :
    b3a_08bb_odBoxOk 4
      ⟨587, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_65 :
    b3a_08bb_odBoxOk 4
      ⟨619, 651, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_66 :
    b3a_08bb_odBoxOk 4
      ⟨651, 683, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_67 :
    b3a_08bb_odBoxOk 4
      ⟨683, 715, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_68 :
    b3a_08bb_odBoxOk 4
      ⟨715, 747, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_69 :
    b3a_08bb_odBoxOk 4
      ⟨747, 779, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_70 :
    b3a_08bb_odBoxOk 4
      ⟨779, 843, 32, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_71 :
    b3a_08bb_odBoxOk 4
      ⟨843, 907, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_72 :
    b3a_08bb_odBoxOk 4
      ⟨907, 971, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_73 :
    b3a_08bb_odBoxOk 4
      ⟨971, 1035, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_74 :
    b3a_08bb_odBoxOk 4
      ⟨1035, 1099, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_75 :
    b3a_08bb_odBoxOk 4
      ⟨1099, 1163, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_76 :
    b3a_08bb_odBoxOk 4
      ⟨1163, 1227, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_77 :
    b3a_08bb_odBoxOk 4
      ⟨1227, 1291, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_78 :
    b3a_08bb_odBoxOk 4
      ⟨1291, 1355, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_79 :
    b3a_08bb_odBoxOk 4
      ⟨1355, 1483, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_80 :
    b3a_08bb_odBoxOk 4
      ⟨1483, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08bb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08bb_pPos b3a_08bb_pNeg b3a_08bb_pPosCol b3a_08bb_pNegCol
      5170 5184 12525 12540 10000 4
      48 1
      475 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08bb_pPos b3a_08bb_pNeg b3a_08bb_pPosCol b3a_08bb_pNegCol
      5170 5184 12525 12540 10000 4
      48 1
      5 1 (b3a_08bb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_59 <|
  hr
private theorem b3a_08bb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08bb_pPos b3a_08bb_pNeg b3a_08bb_pPosCol b3a_08bb_pNegCol
      5170 5184 12525 12540 10000 4
      48 1
      475 32 b3a_08bb_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08bb_od4_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_08bb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08bb_pPos b3a_08bb_pNeg b3a_08bb_pPosCol b3a_08bb_pNegCol
      5170 5184 12525 12540 10000 4
      48 1
      5 1 b3a_08bb_od4_boxes = true :=
  b3a_08bb_od4_ok_s0 <|
  b3a_08bb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
