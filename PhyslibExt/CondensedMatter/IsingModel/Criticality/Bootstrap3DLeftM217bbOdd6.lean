/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217bbCore

/-!
# Mixed Odd Continuum Chunk 6 for `[0.5045, 0.5060] x [1.186875, 1.1900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..7]` for `lm217bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217bb_od6_0 :
    lm217bb_odBoxOk 6 ⟨56, 57, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_1 :
    lm217bb_odBoxOk 6 ⟨57, 58, 8, 33, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_2 :
    lm217bb_odBoxOk 6 ⟨116, 117, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_3 :
    lm217bb_odBoxOk 6 ⟨234, 235, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_4 :
    lm217bb_odBoxOk 6 ⟨235, 236, 32, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_5 :
    lm217bb_odBoxOk 6 ⟨236, 237, 32, 33, 15, 4, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_6 :
    lm217bb_odBoxOk 6 ⟨474, 475, 64, 33, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_7 :
    lm217bb_odBoxOk 6 ⟨475, 476, 64, 33, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_8 :
    lm217bb_odBoxOk 6 ⟨476, 477, 64, 33, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_9 :
    lm217bb_odBoxOk 6 ⟨477, 479, 64, 33, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_10 :
    lm217bb_odBoxOk 6 ⟨479, 481, 64, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_11 :
    lm217bb_odBoxOk 6 ⟨481, 485, 64, 33, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_12 :
    lm217bb_odBoxOk 6 ⟨485, 489, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_13 :
    lm217bb_odBoxOk 6 ⟨489, 497, 64, 33, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_14 :
    lm217bb_odBoxOk 6 ⟨497, 505, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_15 :
    lm217bb_odBoxOk 6 ⟨505, 513, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_16 :
    lm217bb_odBoxOk 6 ⟨513, 529, 64, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_17 :
    lm217bb_odBoxOk 6 ⟨529, 545, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_18 :
    lm217bb_odBoxOk 6 ⟨545, 561, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_19 :
    lm217bb_odBoxOk 6 ⟨561, 577, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_20 :
    lm217bb_odBoxOk 6 ⟨577, 593, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_21 :
    lm217bb_odBoxOk 6 ⟨593, 625, 64, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_22 :
    lm217bb_odBoxOk 6 ⟨625, 657, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_23 :
    lm217bb_odBoxOk 6 ⟨657, 689, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_24 :
    lm217bb_odBoxOk 6 ⟨689, 721, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_25 :
    lm217bb_odBoxOk 6 ⟨721, 753, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_26 :
    lm217bb_odBoxOk 6 ⟨753, 785, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_27 :
    lm217bb_odBoxOk 6 ⟨785, 817, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_28 :
    lm217bb_odBoxOk 6 ⟨817, 849, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_29 :
    lm217bb_odBoxOk 6 ⟨849, 913, 64, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_30 :
    lm217bb_odBoxOk 6 ⟨913, 977, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_31 :
    lm217bb_odBoxOk 6 ⟨977, 1041, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_32 :
    lm217bb_odBoxOk 6 ⟨1041, 1105, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_33 :
    lm217bb_odBoxOk 6 ⟨1105, 1169, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_34 :
    lm217bb_odBoxOk 6 ⟨1169, 1233, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_35 :
    lm217bb_odBoxOk 6 ⟨1233, 1297, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_36 :
    lm217bb_odBoxOk 6 ⟨1297, 1361, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_37 :
    lm217bb_odBoxOk 6 ⟨1361, 1425, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_38 :
    lm217bb_odBoxOk 6 ⟨1425, 1489, 64, 18, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_39 :
    lm217bb_odBoxOk 6 ⟨1489, 1617, 64, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_40 :
    lm217bb_odBoxOk 6 ⟨1617, 1745, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_41 :
    lm217bb_odBoxOk 6 ⟨1745, 1873, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_42 :
    lm217bb_odBoxOk 6 ⟨1873, 2001, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_43 :
    lm217bb_odBoxOk 6 ⟨2001, 2129, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_44 :
    lm217bb_odBoxOk 6 ⟨2129, 2257, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_45 :
    lm217bb_odBoxOk 6 ⟨2257, 2385, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od6_46 :
    lm217bb_odBoxOk 6 ⟨2385, 2560, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm217bb_od6_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217bb_pPos lm217bb_pNeg
      lm217bb_pPosCol lm217bb_pNegCol 4036 4048 9495 9520 8000 6
      40 1 7 1 lm217bb_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od6_46 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm217bb_od7_0 :
    lm217bb_odBoxOk 7 ⟨32, 33, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_1 :
    lm217bb_odBoxOk 7 ⟨33, 34, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_2 :
    lm217bb_odBoxOk 7 ⟨34, 35, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_3 :
    lm217bb_odBoxOk 7 ⟨35, 36, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_4 :
    lm217bb_odBoxOk 7 ⟨36, 37, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_5 :
    lm217bb_odBoxOk 7 ⟨37, 39, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_6 :
    lm217bb_odBoxOk 7 ⟨39, 41, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_7 :
    lm217bb_odBoxOk 7 ⟨41, 43, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_8 :
    lm217bb_odBoxOk 7 ⟨43, 45, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_9 :
    lm217bb_odBoxOk 7 ⟨45, 47, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_10 :
    lm217bb_odBoxOk 7 ⟨47, 49, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_11 :
    lm217bb_odBoxOk 7 ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_12 :
    lm217bb_odBoxOk 7 ⟨51, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_13 :
    lm217bb_odBoxOk 7 ⟨53, 57, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_14 :
    lm217bb_odBoxOk 7 ⟨57, 61, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_15 :
    lm217bb_odBoxOk 7 ⟨61, 65, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_16 :
    lm217bb_odBoxOk 7 ⟨65, 69, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_17 :
    lm217bb_odBoxOk 7 ⟨69, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_18 :
    lm217bb_odBoxOk 7 ⟨73, 77, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_19 :
    lm217bb_odBoxOk 7 ⟨77, 85, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_20 :
    lm217bb_odBoxOk 7 ⟨85, 93, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_21 :
    lm217bb_odBoxOk 7 ⟨93, 101, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_22 :
    lm217bb_odBoxOk 7 ⟨101, 109, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_23 :
    lm217bb_odBoxOk 7 ⟨109, 117, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_24 :
    lm217bb_odBoxOk 7 ⟨117, 125, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_25 :
    lm217bb_odBoxOk 7 ⟨125, 133, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_26 :
    lm217bb_odBoxOk 7 ⟨133, 149, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217bb_od7_27 :
    lm217bb_odBoxOk 7 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm217bb_od7_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217bb_pPos lm217bb_pNeg
      lm217bb_pPosCol lm217bb_pNegCol 4036 4048 9495 9520 8000 7
      40 1 8 1 lm217bb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217bb_od7_27 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
