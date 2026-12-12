/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B32aCore

/-!
# Mixed Odd Chunk 5 for `[0.5105,0.512]x[1.31,1.3125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m5b_32a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_32a_od5_0 :
    m5b_32a_odBoxOk 5
      ⟨48, 49, 8, 42, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_1 :
    m5b_32a_odBoxOk 5
      ⟨98, 99, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_2 :
    m5b_32a_odBoxOk 5
      ⟨99, 100, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_3 :
    m5b_32a_odBoxOk 5
      ⟨100, 101, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_4 :
    m5b_32a_odBoxOk 5
      ⟨101, 102, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_5 :
    m5b_32a_odBoxOk 5
      ⟨102, 103, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_6 :
    m5b_32a_odBoxOk 5
      ⟨103, 104, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_7 :
    m5b_32a_odBoxOk 5
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_8 :
    m5b_32a_odBoxOk 5
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_9 :
    m5b_32a_odBoxOk 5
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_10 :
    m5b_32a_odBoxOk 5
      ⟨211, 212, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_11 :
    m5b_32a_odBoxOk 5
      ⟨212, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_12 :
    m5b_32a_odBoxOk 5
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_13 :
    m5b_32a_odBoxOk 5
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_14 :
    m5b_32a_odBoxOk 5
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_15 :
    m5b_32a_odBoxOk 5
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_16 :
    m5b_32a_odBoxOk 5
      ⟨217, 218, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_17 :
    m5b_32a_odBoxOk 5
      ⟨218, 219, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_18 :
    m5b_32a_odBoxOk 5
      ⟨219, 220, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_19 :
    m5b_32a_odBoxOk 5
      ⟨220, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_20 :
    m5b_32a_odBoxOk 5
      ⟨221, 222, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_21 :
    m5b_32a_odBoxOk 5
      ⟨222, 223, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_22 :
    m5b_32a_odBoxOk 5
      ⟨223, 224, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_23 :
    m5b_32a_odBoxOk 5
      ⟨224, 225, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_24 :
    m5b_32a_odBoxOk 5
      ⟨225, 226, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_25 :
    m5b_32a_odBoxOk 5
      ⟨226, 227, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_26 :
    m5b_32a_odBoxOk 5
      ⟨227, 228, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_27 :
    m5b_32a_odBoxOk 5
      ⟨228, 229, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_28 :
    m5b_32a_odBoxOk 5
      ⟨229, 230, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_29 :
    m5b_32a_odBoxOk 5
      ⟨230, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_30 :
    m5b_32a_odBoxOk 5
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_31 :
    m5b_32a_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_32 :
    m5b_32a_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_33 :
    m5b_32a_odBoxOk 5
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_34 :
    m5b_32a_odBoxOk 5
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_35 :
    m5b_32a_odBoxOk 5
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_36 :
    m5b_32a_odBoxOk 5
      ⟨237, 239, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_37 :
    m5b_32a_odBoxOk 5
      ⟨239, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_38 :
    m5b_32a_odBoxOk 5
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_39 :
    m5b_32a_odBoxOk 5
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_40 :
    m5b_32a_odBoxOk 5
      ⟨245, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_41 :
    m5b_32a_odBoxOk 5
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_42 :
    m5b_32a_odBoxOk 5
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_43 :
    m5b_32a_odBoxOk 5
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_44 :
    m5b_32a_odBoxOk 5
      ⟨253, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_45 :
    m5b_32a_odBoxOk 5
      ⟨255, 259, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_46 :
    m5b_32a_odBoxOk 5
      ⟨259, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_47 :
    m5b_32a_odBoxOk 5
      ⟨263, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_48 :
    m5b_32a_odBoxOk 5
      ⟨267, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_49 :
    m5b_32a_odBoxOk 5
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_50 :
    m5b_32a_odBoxOk 5
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_51 :
    m5b_32a_odBoxOk 5
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_52 :
    m5b_32a_odBoxOk 5
      ⟨283, 287, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_53 :
    m5b_32a_odBoxOk 5
      ⟨287, 291, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_54 :
    m5b_32a_odBoxOk 5
      ⟨291, 299, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_55 :
    m5b_32a_odBoxOk 5
      ⟨299, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_56 :
    m5b_32a_odBoxOk 5
      ⟨307, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_57 :
    m5b_32a_odBoxOk 5
      ⟨315, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_58 :
    m5b_32a_odBoxOk 5
      ⟨323, 331, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_59 :
    m5b_32a_odBoxOk 5
      ⟨331, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_60 :
    m5b_32a_odBoxOk 5
      ⟨339, 347, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_61 :
    m5b_32a_odBoxOk 5
      ⟨347, 355, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_62 :
    m5b_32a_odBoxOk 5
      ⟨355, 363, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_63 :
    m5b_32a_odBoxOk 5
      ⟨363, 371, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_64 :
    m5b_32a_odBoxOk 5
      ⟨371, 379, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_65 :
    m5b_32a_odBoxOk 5
      ⟨379, 395, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_66 :
    m5b_32a_odBoxOk 5
      ⟨395, 411, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_67 :
    m5b_32a_odBoxOk 5
      ⟨411, 427, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_68 :
    m5b_32a_odBoxOk 5
      ⟨427, 443, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_69 :
    m5b_32a_odBoxOk 5
      ⟨443, 459, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_70 :
    m5b_32a_odBoxOk 5
      ⟨459, 475, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_71 :
    m5b_32a_odBoxOk 5
      ⟨475, 491, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_72 :
    m5b_32a_odBoxOk 5
      ⟨491, 507, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_73 :
    m5b_32a_odBoxOk 5
      ⟨507, 523, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_74 :
    m5b_32a_odBoxOk 5
      ⟨523, 539, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_75 :
    m5b_32a_odBoxOk 5
      ⟨539, 555, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_76 :
    m5b_32a_odBoxOk 5
      ⟨555, 587, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_77 :
    m5b_32a_odBoxOk 5
      ⟨587, 619, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_78 :
    m5b_32a_odBoxOk 5
      ⟨619, 651, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_79 :
    m5b_32a_odBoxOk 5
      ⟨651, 683, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_80 :
    m5b_32a_odBoxOk 5
      ⟨683, 715, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_81 :
    m5b_32a_odBoxOk 5
      ⟨715, 747, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_82 :
    m5b_32a_odBoxOk 5
      ⟨747, 779, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_83 :
    m5b_32a_odBoxOk 5
      ⟨779, 811, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_84 :
    m5b_32a_odBoxOk 5
      ⟨811, 843, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_85 :
    m5b_32a_odBoxOk 5
      ⟨843, 875, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_86 :
    m5b_32a_odBoxOk 5
      ⟨875, 907, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_87 :
    m5b_32a_odBoxOk 5
      ⟨907, 971, 32, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_88 :
    m5b_32a_odBoxOk 5
      ⟨971, 1035, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_89 :
    m5b_32a_odBoxOk 5
      ⟨1035, 1099, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_90 :
    m5b_32a_odBoxOk 5
      ⟨1099, 1163, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_91 :
    m5b_32a_odBoxOk 5
      ⟨1163, 1227, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_92 :
    m5b_32a_odBoxOk 5
      ⟨1227, 1291, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_93 :
    m5b_32a_odBoxOk 5
      ⟨1291, 1355, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_94 :
    m5b_32a_odBoxOk 5
      ⟨1355, 1419, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_95 :
    m5b_32a_odBoxOk 5
      ⟨2838, 2955, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_96 :
    m5b_32a_odBoxOk 5
      ⟨2955, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32a_pPos m5b_32a_pNeg m5b_32a_pPosCol m5b_32a_pNegCol
      1021 1024 2620 2625 2000 5
      48 1
      339 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32a_pPos m5b_32a_pNeg m5b_32a_pPosCol m5b_32a_pNegCol
      1021 1024 2620 2625 2000 5
      48 1
      6 1 (m5b_32a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_59 <|
  hr
private theorem m5b_32a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32a_pPos m5b_32a_pNeg m5b_32a_pPosCol m5b_32a_pNegCol
      1021 1024 2620 2625 2000 5
      48 1
      339 32 m5b_32a_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32a_od5_96 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_32a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32a_pPos m5b_32a_pNeg m5b_32a_pPosCol m5b_32a_pNegCol
      1021 1024 2620 2625 2000 5
      48 1
      6 1 m5b_32a_od5_boxes = true :=
  m5b_32a_od5_ok_s0 <|
  m5b_32a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
