/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17bababCore

/-!
# Mixed Odd Chunk 4 for `[0.512,0.512375]x[1.289375,1.29]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7a_17babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_17babab_od4_0 :
    m7a_17babab_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_1 :
    m7a_17babab_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_2 :
    m7a_17babab_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_3 :
    m7a_17babab_odBoxOk 4
      ⟨83, 85, 16, 43, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_4 :
    m7a_17babab_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_5 :
    m7a_17babab_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_6 :
    m7a_17babab_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_7 :
    m7a_17babab_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_8 :
    m7a_17babab_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_9 :
    m7a_17babab_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_10 :
    m7a_17babab_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_11 :
    m7a_17babab_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_12 :
    m7a_17babab_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_13 :
    m7a_17babab_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_14 :
    m7a_17babab_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_15 :
    m7a_17babab_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_16 :
    m7a_17babab_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_17 :
    m7a_17babab_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_18 :
    m7a_17babab_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_19 :
    m7a_17babab_odBoxOk 4
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_20 :
    m7a_17babab_odBoxOk 4
      ⟨193, 194, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_21 :
    m7a_17babab_odBoxOk 4
      ⟨194, 195, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_22 :
    m7a_17babab_odBoxOk 4
      ⟨195, 196, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_23 :
    m7a_17babab_odBoxOk 4
      ⟨196, 197, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_24 :
    m7a_17babab_odBoxOk 4
      ⟨197, 198, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_25 :
    m7a_17babab_odBoxOk 4
      ⟨99, 100, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_26 :
    m7a_17babab_odBoxOk 4
      ⟨100, 101, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_27 :
    m7a_17babab_odBoxOk 4
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_28 :
    m7a_17babab_odBoxOk 4
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_29 :
    m7a_17babab_odBoxOk 4
      ⟨103, 104, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_30 :
    m7a_17babab_odBoxOk 4
      ⟨104, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_31 :
    m7a_17babab_odBoxOk 4
      ⟨105, 106, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_32 :
    m7a_17babab_odBoxOk 4
      ⟨53, 54, 8, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_33 :
    m7a_17babab_odBoxOk 4
      ⟨54, 55, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_34 :
    m7a_17babab_odBoxOk 4
      ⟨55, 56, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_35 :
    m7a_17babab_odBoxOk 4
      ⟨56, 57, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_36 :
    m7a_17babab_odBoxOk 4
      ⟨57, 58, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_37 :
    m7a_17babab_odBoxOk 4
      ⟨58, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_38 :
    m7a_17babab_odBoxOk 4
      ⟨59, 60, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_39 :
    m7a_17babab_odBoxOk 4
      ⟨60, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_40 :
    m7a_17babab_odBoxOk 4
      ⟨61, 62, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_41 :
    m7a_17babab_odBoxOk 4
      ⟨62, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_42 :
    m7a_17babab_odBoxOk 4
      ⟨63, 64, 8, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_43 :
    m7a_17babab_odBoxOk 4
      ⟨64, 65, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_44 :
    m7a_17babab_odBoxOk 4
      ⟨65, 67, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_45 :
    m7a_17babab_odBoxOk 4
      ⟨67, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_46 :
    m7a_17babab_odBoxOk 4
      ⟨69, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_47 :
    m7a_17babab_odBoxOk 4
      ⟨71, 73, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_48 :
    m7a_17babab_odBoxOk 4
      ⟨73, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_49 :
    m7a_17babab_odBoxOk 4
      ⟨75, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_50 :
    m7a_17babab_odBoxOk 4
      ⟨77, 79, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_51 :
    m7a_17babab_odBoxOk 4
      ⟨79, 81, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_52 :
    m7a_17babab_odBoxOk 4
      ⟨81, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_53 :
    m7a_17babab_odBoxOk 4
      ⟨83, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_54 :
    m7a_17babab_odBoxOk 4
      ⟨85, 87, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_55 :
    m7a_17babab_odBoxOk 4
      ⟨87, 89, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_56 :
    m7a_17babab_odBoxOk 4
      ⟨89, 91, 8, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_57 :
    m7a_17babab_odBoxOk 4
      ⟨91, 93, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_58 :
    m7a_17babab_odBoxOk 4
      ⟨93, 95, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_59 :
    m7a_17babab_odBoxOk 4
      ⟨95, 99, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_60 :
    m7a_17babab_odBoxOk 4
      ⟨99, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_61 :
    m7a_17babab_odBoxOk 4
      ⟨103, 107, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_62 :
    m7a_17babab_odBoxOk 4
      ⟨107, 111, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_63 :
    m7a_17babab_odBoxOk 4
      ⟨111, 115, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_64 :
    m7a_17babab_odBoxOk 4
      ⟨115, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_65 :
    m7a_17babab_odBoxOk 4
      ⟨119, 123, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_66 :
    m7a_17babab_odBoxOk 4
      ⟨123, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_67 :
    m7a_17babab_odBoxOk 4
      ⟨127, 131, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_68 :
    m7a_17babab_odBoxOk 4
      ⟨131, 139, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_69 :
    m7a_17babab_odBoxOk 4
      ⟨139, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_70 :
    m7a_17babab_odBoxOk 4
      ⟨147, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_71 :
    m7a_17babab_odBoxOk 4
      ⟨155, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_72 :
    m7a_17babab_odBoxOk 4
      ⟨163, 171, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_73 :
    m7a_17babab_odBoxOk 4
      ⟨171, 179, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_74 :
    m7a_17babab_odBoxOk 4
      ⟨179, 187, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_75 :
    m7a_17babab_odBoxOk 4
      ⟨187, 195, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_76 :
    m7a_17babab_odBoxOk 4
      ⟨195, 211, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_77 :
    m7a_17babab_odBoxOk 4
      ⟨211, 227, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_78 :
    m7a_17babab_odBoxOk 4
      ⟨227, 243, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_79 :
    m7a_17babab_odBoxOk 4
      ⟨243, 259, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_80 :
    m7a_17babab_odBoxOk 4
      ⟨259, 275, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_81 :
    m7a_17babab_odBoxOk 4
      ⟨275, 291, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_82 :
    m7a_17babab_odBoxOk 4
      ⟨291, 307, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_83 :
    m7a_17babab_odBoxOk 4
      ⟨307, 323, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_84 :
    m7a_17babab_odBoxOk 4
      ⟨323, 355, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_85 :
    m7a_17babab_odBoxOk 4
      ⟨355, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 4
      48 1
      99 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 4
      48 1
      5 1 (m7a_17babab_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_59 <|
  hr
private theorem m7a_17babab_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 4
      48 1
      99 8 m7a_17babab_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od4_85 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_17babab_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 4
      48 1
      5 1 m7a_17babab_od4_boxes = true :=
  m7a_17babab_od4_ok_s0 <|
  m7a_17babab_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
