/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207baCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5030, 0.5045] x [1.18375, 1.186875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm207ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm207ba_od2_0 :
    lm207ba_odBoxOk 2 ⟨24, 25, 8, 37, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_1 :
    lm207ba_odBoxOk 2 ⟨50, 51, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_2 :
    lm207ba_odBoxOk 2 ⟨51, 52, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_3 :
    lm207ba_odBoxOk 2 ⟨104, 105, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_4 :
    lm207ba_odBoxOk 2 ⟨105, 106, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_5 :
    lm207ba_odBoxOk 2 ⟨106, 107, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_6 :
    lm207ba_odBoxOk 2 ⟨107, 108, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_7 :
    lm207ba_odBoxOk 2 ⟨108, 109, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_8 :
    lm207ba_odBoxOk 2 ⟨109, 111, 32, 37, 13, 4, true⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_9 :
    lm207ba_odBoxOk 2 ⟨111, 113, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_10 :
    lm207ba_odBoxOk 2 ⟨113, 114, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_11 :
    lm207ba_odBoxOk 2 ⟨57, 58, 16, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_12 :
    lm207ba_odBoxOk 2 ⟨58, 59, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_13 :
    lm207ba_odBoxOk 2 ⟨59, 60, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_14 :
    lm207ba_odBoxOk 2 ⟨60, 61, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_15 :
    lm207ba_odBoxOk 2 ⟨61, 62, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_16 :
    lm207ba_odBoxOk 2 ⟨62, 63, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_17 :
    lm207ba_odBoxOk 2 ⟨63, 64, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_18 :
    lm207ba_odBoxOk 2 ⟨64, 65, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_19 :
    lm207ba_odBoxOk 2 ⟨65, 67, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_20 :
    lm207ba_odBoxOk 2 ⟨67, 69, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_21 :
    lm207ba_odBoxOk 2 ⟨69, 70, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_22 :
    lm207ba_odBoxOk 2 ⟨70, 71, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_23 :
    lm207ba_odBoxOk 2 ⟨71, 72, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_24 :
    lm207ba_odBoxOk 2 ⟨72, 73, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_25 :
    lm207ba_odBoxOk 2 ⟨73, 74, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_26 :
    lm207ba_odBoxOk 2 ⟨74, 75, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_27 :
    lm207ba_odBoxOk 2 ⟨75, 76, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_28 :
    lm207ba_odBoxOk 2 ⟨76, 77, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_29 :
    lm207ba_odBoxOk 2 ⟨77, 78, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_30 :
    lm207ba_odBoxOk 2 ⟨156, 157, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_31 :
    lm207ba_odBoxOk 2 ⟨157, 158, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_32 :
    lm207ba_odBoxOk 2 ⟨158, 159, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_33 :
    lm207ba_odBoxOk 2 ⟨159, 160, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_34 :
    lm207ba_odBoxOk 2 ⟨160, 161, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_35 :
    lm207ba_odBoxOk 2 ⟨161, 162, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_36 :
    lm207ba_odBoxOk 2 ⟨81, 82, 16, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_37 :
    lm207ba_odBoxOk 2 ⟨82, 83, 16, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_38 :
    lm207ba_odBoxOk 2 ⟨83, 84, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_39 :
    lm207ba_odBoxOk 2 ⟨84, 85, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_40 :
    lm207ba_odBoxOk 2 ⟨85, 86, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_41 :
    lm207ba_odBoxOk 2 ⟨43, 44, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_42 :
    lm207ba_odBoxOk 2 ⟨44, 45, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_43 :
    lm207ba_odBoxOk 2 ⟨45, 46, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_44 :
    lm207ba_odBoxOk 2 ⟨46, 47, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_45 :
    lm207ba_odBoxOk 2 ⟨47, 48, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_46 :
    lm207ba_odBoxOk 2 ⟨48, 49, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_47 :
    lm207ba_odBoxOk 2 ⟨49, 51, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_48 :
    lm207ba_odBoxOk 2 ⟨51, 53, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_49 :
    lm207ba_odBoxOk 2 ⟨53, 55, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_50 :
    lm207ba_odBoxOk 2 ⟨55, 57, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_51 :
    lm207ba_odBoxOk 2 ⟨57, 59, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_52 :
    lm207ba_odBoxOk 2 ⟨59, 61, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_53 :
    lm207ba_odBoxOk 2 ⟨61, 63, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_54 :
    lm207ba_odBoxOk 2 ⟨63, 67, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_55 :
    lm207ba_odBoxOk 2 ⟨67, 71, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_56 :
    lm207ba_odBoxOk 2 ⟨71, 75, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_57 :
    lm207ba_odBoxOk 2 ⟨75, 79, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_58 :
    lm207ba_odBoxOk 2 ⟨79, 83, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_59 :
    lm207ba_odBoxOk 2 ⟨83, 87, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_60 :
    lm207ba_odBoxOk 2 ⟨87, 91, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_61 :
    lm207ba_odBoxOk 2 ⟨91, 95, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_62 :
    lm207ba_odBoxOk 2 ⟨95, 99, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_63 :
    lm207ba_odBoxOk 2 ⟨99, 107, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_64 :
    lm207ba_odBoxOk 2 ⟨107, 115, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_65 :
    lm207ba_odBoxOk 2 ⟨115, 123, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_66 :
    lm207ba_odBoxOk 2 ⟨123, 131, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_67 :
    lm207ba_odBoxOk 2 ⟨131, 139, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_68 :
    lm207ba_odBoxOk 2 ⟨139, 147, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_69 :
    lm207ba_odBoxOk 2 ⟨147, 155, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_70 :
    lm207ba_odBoxOk 2 ⟨155, 163, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_71 :
    lm207ba_odBoxOk 2 ⟨163, 171, 8, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_72 :
    lm207ba_odBoxOk 2 ⟨171, 179, 8, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_73 :
    lm207ba_odBoxOk 2 ⟨179, 195, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_74 :
    lm207ba_odBoxOk 2 ⟨195, 211, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_75 :
    lm207ba_odBoxOk 2 ⟨211, 227, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_76 :
    lm207ba_odBoxOk 2 ⟨227, 243, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_77 :
    lm207ba_odBoxOk 2 ⟨243, 259, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_78 :
    lm207ba_odBoxOk 2 ⟨259, 275, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_79 :
    lm207ba_odBoxOk 2 ⟨275, 291, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_80 :
    lm207ba_odBoxOk 2 ⟨582, 611, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_81 :
    lm207ba_odBoxOk 2 ⟨611, 640, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od2_ok_s0 {rest : List OddFastBox}
    (hr :
      checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207ba_pPos lm207ba_pNeg
      lm207ba_pPosCol lm207ba_pNegCol 4024 4036 9470 9495 8000 2
      40 1
      87 8 rest = true) :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207ba_pPos lm207ba_pNeg
      lm207ba_pPosCol lm207ba_pNegCol 4024 4036 9470 9495 8000 2
      40 1
      3 1 (lm207ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_59 <|
  hr
private theorem lm207ba_od2_ok_last :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207ba_pPos lm207ba_pNeg
      lm207ba_pPosCol lm207ba_pNegCol 4024 4036 9470 9495 8000 2
      40 1
      87 8 lm207ba_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od2_81 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem lm207ba_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207ba_pPos lm207ba_pNeg
      lm207ba_pPosCol lm207ba_pNegCol 4024 4036 9470 9495 8000 2
      40 1
      3 1 lm207ba_od2_boxes = true :=
  lm207ba_od2_ok_s0 <|
  lm207ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
