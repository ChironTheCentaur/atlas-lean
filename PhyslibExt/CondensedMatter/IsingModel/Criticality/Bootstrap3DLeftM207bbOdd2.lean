/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5030, 0.5045] x [1.186875, 1.1900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm207bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm207bb_od2_0 :
    lm207bb_odBoxOk 2 ⟨24, 25, 8, 37, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_1 :
    lm207bb_odBoxOk 2 ⟨50, 51, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_2 :
    lm207bb_odBoxOk 2 ⟨51, 52, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_3 :
    lm207bb_odBoxOk 2 ⟨104, 105, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_4 :
    lm207bb_odBoxOk 2 ⟨105, 106, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_5 :
    lm207bb_odBoxOk 2 ⟨106, 107, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_6 :
    lm207bb_odBoxOk 2 ⟨107, 108, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_7 :
    lm207bb_odBoxOk 2 ⟨108, 109, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_8 :
    lm207bb_odBoxOk 2 ⟨109, 110, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_9 :
    lm207bb_odBoxOk 2 ⟨55, 56, 16, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_10 :
    lm207bb_odBoxOk 2 ⟨112, 113, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_11 :
    lm207bb_odBoxOk 2 ⟨113, 114, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_12 :
    lm207bb_odBoxOk 2 ⟨57, 58, 16, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_13 :
    lm207bb_odBoxOk 2 ⟨58, 59, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_14 :
    lm207bb_odBoxOk 2 ⟨59, 60, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_15 :
    lm207bb_odBoxOk 2 ⟨60, 61, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_16 :
    lm207bb_odBoxOk 2 ⟨61, 62, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_17 :
    lm207bb_odBoxOk 2 ⟨62, 63, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_18 :
    lm207bb_odBoxOk 2 ⟨63, 64, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_19 :
    lm207bb_odBoxOk 2 ⟨64, 65, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_20 :
    lm207bb_odBoxOk 2 ⟨65, 67, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_21 :
    lm207bb_odBoxOk 2 ⟨67, 69, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_22 :
    lm207bb_odBoxOk 2 ⟨69, 70, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_23 :
    lm207bb_odBoxOk 2 ⟨70, 71, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_24 :
    lm207bb_odBoxOk 2 ⟨71, 72, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_25 :
    lm207bb_odBoxOk 2 ⟨72, 73, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_26 :
    lm207bb_odBoxOk 2 ⟨73, 74, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_27 :
    lm207bb_odBoxOk 2 ⟨74, 75, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_28 :
    lm207bb_odBoxOk 2 ⟨75, 76, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_29 :
    lm207bb_odBoxOk 2 ⟨76, 77, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_30 :
    lm207bb_odBoxOk 2 ⟨154, 155, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_31 :
    lm207bb_odBoxOk 2 ⟨155, 156, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_32 :
    lm207bb_odBoxOk 2 ⟨156, 157, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_33 :
    lm207bb_odBoxOk 2 ⟨157, 158, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_34 :
    lm207bb_odBoxOk 2 ⟨158, 159, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_35 :
    lm207bb_odBoxOk 2 ⟨159, 160, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_36 :
    lm207bb_odBoxOk 2 ⟨160, 161, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_37 :
    lm207bb_odBoxOk 2 ⟨161, 162, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_38 :
    lm207bb_odBoxOk 2 ⟨162, 163, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_39 :
    lm207bb_odBoxOk 2 ⟨163, 165, 32, 35, 12, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_40 :
    lm207bb_odBoxOk 2 ⟨165, 167, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_41 :
    lm207bb_odBoxOk 2 ⟨167, 169, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_42 :
    lm207bb_odBoxOk 2 ⟨169, 171, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_43 :
    lm207bb_odBoxOk 2 ⟨171, 173, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_44 :
    lm207bb_odBoxOk 2 ⟨173, 177, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_45 :
    lm207bb_odBoxOk 2 ⟨177, 181, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_46 :
    lm207bb_odBoxOk 2 ⟨181, 185, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_47 :
    lm207bb_odBoxOk 2 ⟨185, 189, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_48 :
    lm207bb_odBoxOk 2 ⟨189, 193, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_49 :
    lm207bb_odBoxOk 2 ⟨193, 197, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_50 :
    lm207bb_odBoxOk 2 ⟨197, 205, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_51 :
    lm207bb_odBoxOk 2 ⟨205, 213, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_52 :
    lm207bb_odBoxOk 2 ⟨213, 221, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_53 :
    lm207bb_odBoxOk 2 ⟨221, 229, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_54 :
    lm207bb_odBoxOk 2 ⟨229, 237, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_55 :
    lm207bb_odBoxOk 2 ⟨237, 245, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_56 :
    lm207bb_odBoxOk 2 ⟨245, 253, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_57 :
    lm207bb_odBoxOk 2 ⟨253, 269, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_58 :
    lm207bb_odBoxOk 2 ⟨269, 285, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_59 :
    lm207bb_odBoxOk 2 ⟨285, 301, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_60 :
    lm207bb_odBoxOk 2 ⟨301, 317, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_61 :
    lm207bb_odBoxOk 2 ⟨317, 333, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_62 :
    lm207bb_odBoxOk 2 ⟨333, 349, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_63 :
    lm207bb_odBoxOk 2 ⟨349, 365, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_64 :
    lm207bb_odBoxOk 2 ⟨365, 381, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_65 :
    lm207bb_odBoxOk 2 ⟨381, 397, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_66 :
    lm207bb_odBoxOk 2 ⟨397, 429, 32, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_67 :
    lm207bb_odBoxOk 2 ⟨429, 461, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_68 :
    lm207bb_odBoxOk 2 ⟨461, 493, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_69 :
    lm207bb_odBoxOk 2 ⟨493, 525, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_70 :
    lm207bb_odBoxOk 2 ⟨525, 557, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_71 :
    lm207bb_odBoxOk 2 ⟨557, 589, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_72 :
    lm207bb_odBoxOk 2 ⟨589, 621, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_73 :
    lm207bb_odBoxOk 2 ⟨621, 653, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_74 :
    lm207bb_odBoxOk 2 ⟨653, 685, 32, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_75 :
    lm207bb_odBoxOk 2 ⟨685, 717, 32, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_76 :
    lm207bb_odBoxOk 2 ⟨717, 781, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_77 :
    lm207bb_odBoxOk 2 ⟨781, 845, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_78 :
    lm207bb_odBoxOk 2 ⟨845, 909, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_79 :
    lm207bb_odBoxOk 2 ⟨909, 973, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_80 :
    lm207bb_odBoxOk 2 ⟨973, 1037, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_81 :
    lm207bb_odBoxOk 2 ⟨1037, 1101, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_82 :
    lm207bb_odBoxOk 2 ⟨1101, 1165, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_83 :
    lm207bb_odBoxOk 2 ⟨2330, 2445, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_84 :
    lm207bb_odBoxOk 2 ⟨2445, 2560, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od2_ok_s0 {rest : List OddFastBox}
    (hr :
      checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 2
      40 1
      301 32 rest = true) :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 2
      40 1
      3 1 (lm207bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_59 <|
  hr
private theorem lm207bb_od2_ok_last :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 2
      40 1
      301 32 lm207bb_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od2_84 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem lm207bb_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 2
      40 1
      3 1 lm207bb_od2_boxes = true :=
  lm207bb_od2_ok_s0 <|
  lm207bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
