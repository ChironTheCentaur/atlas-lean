/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap05bbCore

/-!
# Mixed Odd Continuum Chunk 7 for `[0.501875, 0.5030] x [1.147375, 1.1500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..27]` for `lm1Cap05bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap05bb_od10_0 :
    lm1Cap05bb_odBoxOk 10 ⟨22, 23, 2, 29, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_1 :
    lm1Cap05bb_odBoxOk 10 ⟨46, 47, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_2 :
    lm1Cap05bb_odBoxOk 10 ⟨47, 49, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_3 :
    lm1Cap05bb_odBoxOk 10 ⟨49, 51, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_4 :
    lm1Cap05bb_odBoxOk 10 ⟨51, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_5 :
    lm1Cap05bb_odBoxOk 10 ⟨53, 55, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_6 :
    lm1Cap05bb_odBoxOk 10 ⟨55, 57, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_7 :
    lm1Cap05bb_odBoxOk 10 ⟨57, 59, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_8 :
    lm1Cap05bb_odBoxOk 10 ⟨59, 63, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_9 :
    lm1Cap05bb_odBoxOk 10 ⟨63, 67, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_10 :
    lm1Cap05bb_odBoxOk 10 ⟨67, 71, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_11 :
    lm1Cap05bb_odBoxOk 10 ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_12 :
    lm1Cap05bb_odBoxOk 10 ⟨75, 79, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_13 :
    lm1Cap05bb_odBoxOk 10 ⟨79, 83, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_14 :
    lm1Cap05bb_odBoxOk 10 ⟨83, 87, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_15 :
    lm1Cap05bb_odBoxOk 10 ⟨87, 91, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_16 :
    lm1Cap05bb_odBoxOk 10 ⟨91, 99, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_17 :
    lm1Cap05bb_odBoxOk 10 ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_18 :
    lm1Cap05bb_odBoxOk 10 ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_19 :
    lm1Cap05bb_odBoxOk 10 ⟨115, 123, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_20 :
    lm1Cap05bb_odBoxOk 10 ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_21 :
    lm1Cap05bb_odBoxOk 10 ⟨131, 139, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_22 :
    lm1Cap05bb_odBoxOk 10 ⟨139, 147, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od10_23 :
    lm1Cap05bb_odBoxOk 10 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od10_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 10
      40 1 11 1 lm1Cap05bb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od10_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od11_0 :
    lm1Cap05bb_odBoxOk 11 ⟨24, 25, 2, 28, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_1 :
    lm1Cap05bb_odBoxOk 11 ⟨50, 51, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_2 :
    lm1Cap05bb_odBoxOk 11 ⟨51, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_3 :
    lm1Cap05bb_odBoxOk 11 ⟨53, 55, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_4 :
    lm1Cap05bb_odBoxOk 11 ⟨55, 59, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_5 :
    lm1Cap05bb_odBoxOk 11 ⟨59, 63, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_6 :
    lm1Cap05bb_odBoxOk 11 ⟨63, 67, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_7 :
    lm1Cap05bb_odBoxOk 11 ⟨67, 71, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_8 :
    lm1Cap05bb_odBoxOk 11 ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_9 :
    lm1Cap05bb_odBoxOk 11 ⟨75, 79, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_10 :
    lm1Cap05bb_odBoxOk 11 ⟨79, 83, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_11 :
    lm1Cap05bb_odBoxOk 11 ⟨83, 91, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_12 :
    lm1Cap05bb_odBoxOk 11 ⟨91, 99, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_13 :
    lm1Cap05bb_odBoxOk 11 ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_14 :
    lm1Cap05bb_odBoxOk 11 ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_15 :
    lm1Cap05bb_odBoxOk 11 ⟨115, 123, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_16 :
    lm1Cap05bb_odBoxOk 11 ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_17 :
    lm1Cap05bb_odBoxOk 11 ⟨131, 139, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_18 :
    lm1Cap05bb_odBoxOk 11 ⟨139, 155, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od11_19 :
    lm1Cap05bb_odBoxOk 11 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od11_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 11
      40 1 12 1 lm1Cap05bb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od11_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od12_0 :
    lm1Cap05bb_odBoxOk 12 ⟨26, 27, 2, 27, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_1 :
    lm1Cap05bb_odBoxOk 12 ⟨54, 55, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_2 :
    lm1Cap05bb_odBoxOk 12 ⟨55, 57, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_3 :
    lm1Cap05bb_odBoxOk 12 ⟨57, 59, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_4 :
    lm1Cap05bb_odBoxOk 12 ⟨59, 61, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_5 :
    lm1Cap05bb_odBoxOk 12 ⟨61, 63, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_6 :
    lm1Cap05bb_odBoxOk 12 ⟨63, 65, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_7 :
    lm1Cap05bb_odBoxOk 12 ⟨65, 69, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_8 :
    lm1Cap05bb_odBoxOk 12 ⟨69, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_9 :
    lm1Cap05bb_odBoxOk 12 ⟨73, 77, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_10 :
    lm1Cap05bb_odBoxOk 12 ⟨77, 81, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_11 :
    lm1Cap05bb_odBoxOk 12 ⟨81, 85, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_12 :
    lm1Cap05bb_odBoxOk 12 ⟨85, 89, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_13 :
    lm1Cap05bb_odBoxOk 12 ⟨89, 93, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_14 :
    lm1Cap05bb_odBoxOk 12 ⟨93, 101, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_15 :
    lm1Cap05bb_odBoxOk 12 ⟨101, 109, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_16 :
    lm1Cap05bb_odBoxOk 12 ⟨109, 117, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_17 :
    lm1Cap05bb_odBoxOk 12 ⟨117, 125, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_18 :
    lm1Cap05bb_odBoxOk 12 ⟨125, 133, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_19 :
    lm1Cap05bb_odBoxOk 12 ⟨133, 141, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_20 :
    lm1Cap05bb_odBoxOk 12 ⟨141, 149, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od12_21 :
    lm1Cap05bb_odBoxOk 12 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od12_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 12
      40 1 13 1 lm1Cap05bb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od12_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od13_0 :
    lm1Cap05bb_odBoxOk 13 ⟨28, 29, 2, 26, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_1 :
    lm1Cap05bb_odBoxOk 13 ⟨29, 30, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_2 :
    lm1Cap05bb_odBoxOk 13 ⟨30, 31, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_3 :
    lm1Cap05bb_odBoxOk 13 ⟨31, 33, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_4 :
    lm1Cap05bb_odBoxOk 13 ⟨33, 35, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_5 :
    lm1Cap05bb_odBoxOk 13 ⟨35, 37, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_6 :
    lm1Cap05bb_odBoxOk 13 ⟨37, 39, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_7 :
    lm1Cap05bb_odBoxOk 13 ⟨39, 41, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_8 :
    lm1Cap05bb_odBoxOk 13 ⟨41, 45, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_9 :
    lm1Cap05bb_odBoxOk 13 ⟨45, 49, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_10 :
    lm1Cap05bb_odBoxOk 13 ⟨49, 53, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_11 :
    lm1Cap05bb_odBoxOk 13 ⟨53, 57, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_12 :
    lm1Cap05bb_odBoxOk 13 ⟨57, 61, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_13 :
    lm1Cap05bb_odBoxOk 13 ⟨61, 65, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_14 :
    lm1Cap05bb_odBoxOk 13 ⟨65, 69, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_15 :
    lm1Cap05bb_odBoxOk 13 ⟨69, 77, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od13_16 :
    lm1Cap05bb_odBoxOk 13 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od13_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 13
      40 1 14 1 lm1Cap05bb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od13_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od14_0 :
    lm1Cap05bb_odBoxOk 14 ⟨30, 31, 2, 25, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_1 :
    lm1Cap05bb_odBoxOk 14 ⟨31, 32, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_2 :
    lm1Cap05bb_odBoxOk 14 ⟨32, 33, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_3 :
    lm1Cap05bb_odBoxOk 14 ⟨33, 34, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_4 :
    lm1Cap05bb_odBoxOk 14 ⟨34, 35, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_5 :
    lm1Cap05bb_odBoxOk 14 ⟨35, 36, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_6 :
    lm1Cap05bb_odBoxOk 14 ⟨18, 19, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_7 :
    lm1Cap05bb_odBoxOk 14 ⟨19, 20, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_8 :
    lm1Cap05bb_odBoxOk 14 ⟨20, 21, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_9 :
    lm1Cap05bb_odBoxOk 14 ⟨21, 22, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_10 :
    lm1Cap05bb_odBoxOk 14 ⟨22, 23, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_11 :
    lm1Cap05bb_odBoxOk 14 ⟨23, 24, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_12 :
    lm1Cap05bb_odBoxOk 14 ⟨24, 25, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_13 :
    lm1Cap05bb_odBoxOk 14 ⟨25, 27, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_14 :
    lm1Cap05bb_odBoxOk 14 ⟨27, 29, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_15 :
    lm1Cap05bb_odBoxOk 14 ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_16 :
    lm1Cap05bb_odBoxOk 14 ⟨31, 33, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_17 :
    lm1Cap05bb_odBoxOk 14 ⟨33, 35, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_18 :
    lm1Cap05bb_odBoxOk 14 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od14_19 :
    lm1Cap05bb_odBoxOk 14 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od14_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 14
      40 1 15 1 lm1Cap05bb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od14_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od15_0 :
    lm1Cap05bb_odBoxOk 15 ⟨32, 33, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od15_1 :
    lm1Cap05bb_odBoxOk 15 ⟨33, 34, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od15_2 :
    lm1Cap05bb_odBoxOk 15 ⟨17, 18, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od15_3 :
    lm1Cap05bb_odBoxOk 15 ⟨18, 19, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od15_4 :
    lm1Cap05bb_odBoxOk 15 ⟨19, 20, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od15_5 :
    lm1Cap05bb_odBoxOk 15 ⟨20, 21, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od15_6 :
    lm1Cap05bb_odBoxOk 15 ⟨21, 23, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od15_7 :
    lm1Cap05bb_odBoxOk 15 ⟨23, 25, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od15_8 :
    lm1Cap05bb_odBoxOk 15 ⟨25, 27, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od15_9 :
    lm1Cap05bb_odBoxOk 15 ⟨27, 29, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od15_10 :
    lm1Cap05bb_odBoxOk 15 ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od15_11 :
    lm1Cap05bb_odBoxOk 15 ⟨31, 33, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od15_12 :
    lm1Cap05bb_odBoxOk 15 ⟨33, 35, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od15_13 :
    lm1Cap05bb_odBoxOk 15 ⟨35, 39, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od15_14 :
    lm1Cap05bb_odBoxOk 15 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od15_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 15
      40 1 16 1 lm1Cap05bb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od15_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od16_0 :
    lm1Cap05bb_odBoxOk 16 ⟨34, 35, 2, 23, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_1 :
    lm1Cap05bb_odBoxOk 16 ⟨35, 36, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_2 :
    lm1Cap05bb_odBoxOk 16 ⟨36, 37, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_3 :
    lm1Cap05bb_odBoxOk 16 ⟨37, 39, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_4 :
    lm1Cap05bb_odBoxOk 16 ⟨39, 41, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_5 :
    lm1Cap05bb_odBoxOk 16 ⟨41, 43, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_6 :
    lm1Cap05bb_odBoxOk 16 ⟨43, 45, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_7 :
    lm1Cap05bb_odBoxOk 16 ⟨45, 47, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_8 :
    lm1Cap05bb_odBoxOk 16 ⟨47, 49, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_9 :
    lm1Cap05bb_odBoxOk 16 ⟨49, 51, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_10 :
    lm1Cap05bb_odBoxOk 16 ⟨51, 53, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_11 :
    lm1Cap05bb_odBoxOk 16 ⟨53, 57, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_12 :
    lm1Cap05bb_odBoxOk 16 ⟨57, 61, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_13 :
    lm1Cap05bb_odBoxOk 16 ⟨61, 65, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_14 :
    lm1Cap05bb_odBoxOk 16 ⟨65, 69, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_15 :
    lm1Cap05bb_odBoxOk 16 ⟨69, 73, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od16_16 :
    lm1Cap05bb_odBoxOk 16 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od16_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 16
      40 1 17 1 lm1Cap05bb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od16_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od17_0 :
    lm1Cap05bb_odBoxOk 17 ⟨36, 37, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od17_1 :
    lm1Cap05bb_odBoxOk 17 ⟨37, 38, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od17_2 :
    lm1Cap05bb_odBoxOk 17 ⟨19, 20, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od17_3 :
    lm1Cap05bb_odBoxOk 17 ⟨20, 21, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od17_4 :
    lm1Cap05bb_odBoxOk 17 ⟨21, 22, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od17_5 :
    lm1Cap05bb_odBoxOk 17 ⟨22, 24, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od17_6 :
    lm1Cap05bb_odBoxOk 17 ⟨24, 26, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od17_7 :
    lm1Cap05bb_odBoxOk 17 ⟨26, 28, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od17_8 :
    lm1Cap05bb_odBoxOk 17 ⟨28, 30, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od17_9 :
    lm1Cap05bb_odBoxOk 17 ⟨30, 32, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od17_10 :
    lm1Cap05bb_odBoxOk 17 ⟨32, 34, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od17_11 :
    lm1Cap05bb_odBoxOk 17 ⟨34, 36, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od17_12 :
    lm1Cap05bb_odBoxOk 17 ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od17_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 17
      40 1 18 1 lm1Cap05bb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od17_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od18_0 :
    lm1Cap05bb_odBoxOk 18 ⟨38, 39, 2, 21, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_1 :
    lm1Cap05bb_odBoxOk 18 ⟨39, 40, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_2 :
    lm1Cap05bb_odBoxOk 18 ⟨40, 41, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_3 :
    lm1Cap05bb_odBoxOk 18 ⟨41, 43, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_4 :
    lm1Cap05bb_odBoxOk 18 ⟨43, 45, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_5 :
    lm1Cap05bb_odBoxOk 18 ⟨45, 47, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_6 :
    lm1Cap05bb_odBoxOk 18 ⟨47, 49, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_7 :
    lm1Cap05bb_odBoxOk 18 ⟨49, 51, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_8 :
    lm1Cap05bb_odBoxOk 18 ⟨51, 53, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_9 :
    lm1Cap05bb_odBoxOk 18 ⟨53, 55, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_10 :
    lm1Cap05bb_odBoxOk 18 ⟨55, 59, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_11 :
    lm1Cap05bb_odBoxOk 18 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_12 :
    lm1Cap05bb_odBoxOk 18 ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_13 :
    lm1Cap05bb_odBoxOk 18 ⟨67, 71, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_14 :
    lm1Cap05bb_odBoxOk 18 ⟨71, 75, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od18_15 :
    lm1Cap05bb_odBoxOk 18 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od18_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 18
      40 1 19 1 lm1Cap05bb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od18_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od19_0 :
    lm1Cap05bb_odBoxOk 19 ⟨40, 41, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od19_1 :
    lm1Cap05bb_odBoxOk 19 ⟨41, 42, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od19_2 :
    lm1Cap05bb_odBoxOk 19 ⟨21, 22, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od19_3 :
    lm1Cap05bb_odBoxOk 19 ⟨22, 23, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od19_4 :
    lm1Cap05bb_odBoxOk 19 ⟨23, 25, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od19_5 :
    lm1Cap05bb_odBoxOk 19 ⟨25, 27, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od19_6 :
    lm1Cap05bb_odBoxOk 19 ⟨27, 29, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od19_7 :
    lm1Cap05bb_odBoxOk 19 ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od19_8 :
    lm1Cap05bb_odBoxOk 19 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od19_9 :
    lm1Cap05bb_odBoxOk 19 ⟨33, 35, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od19_10 :
    lm1Cap05bb_odBoxOk 19 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od19_11 :
    lm1Cap05bb_odBoxOk 19 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od19_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 19
      40 1 20 1 lm1Cap05bb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od19_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od20_0 :
    lm1Cap05bb_odBoxOk 20 ⟨42, 43, 2, 19, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od20_1 :
    lm1Cap05bb_odBoxOk 20 ⟨43, 44, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od20_2 :
    lm1Cap05bb_odBoxOk 20 ⟨22, 23, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od20_3 :
    lm1Cap05bb_odBoxOk 20 ⟨23, 24, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od20_4 :
    lm1Cap05bb_odBoxOk 20 ⟨24, 25, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od20_5 :
    lm1Cap05bb_odBoxOk 20 ⟨25, 26, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od20_6 :
    lm1Cap05bb_odBoxOk 20 ⟨26, 27, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od20_7 :
    lm1Cap05bb_odBoxOk 20 ⟨27, 28, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od20_8 :
    lm1Cap05bb_odBoxOk 20 ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od20_9 :
    lm1Cap05bb_odBoxOk 20 ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od20_10 :
    lm1Cap05bb_odBoxOk 20 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od20_11 :
    lm1Cap05bb_odBoxOk 20 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od20_12 :
    lm1Cap05bb_odBoxOk 20 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od20_13 :
    lm1Cap05bb_odBoxOk 20 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od20_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 20
      40 1 21 1 lm1Cap05bb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od20_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od21_0 :
    lm1Cap05bb_odBoxOk 21 ⟨44, 45, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od21_1 :
    lm1Cap05bb_odBoxOk 21 ⟨45, 46, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od21_2 :
    lm1Cap05bb_odBoxOk 21 ⟨23, 24, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od21_3 :
    lm1Cap05bb_odBoxOk 21 ⟨24, 25, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od21_4 :
    lm1Cap05bb_odBoxOk 21 ⟨25, 27, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od21_5 :
    lm1Cap05bb_odBoxOk 21 ⟨27, 29, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od21_6 :
    lm1Cap05bb_odBoxOk 21 ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od21_7 :
    lm1Cap05bb_odBoxOk 21 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od21_8 :
    lm1Cap05bb_odBoxOk 21 ⟨33, 35, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od21_9 :
    lm1Cap05bb_odBoxOk 21 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od21_10 :
    lm1Cap05bb_odBoxOk 21 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od21_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 21
      40 1 22 1 lm1Cap05bb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od22_0 :
    lm1Cap05bb_odBoxOk 22 ⟨46, 47, 2, 17, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od22_1 :
    lm1Cap05bb_odBoxOk 22 ⟨47, 48, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od22_2 :
    lm1Cap05bb_odBoxOk 22 ⟨24, 25, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od22_3 :
    lm1Cap05bb_odBoxOk 22 ⟨25, 26, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od22_4 :
    lm1Cap05bb_odBoxOk 22 ⟨26, 27, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od22_5 :
    lm1Cap05bb_odBoxOk 22 ⟨27, 28, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od22_6 :
    lm1Cap05bb_odBoxOk 22 ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od22_7 :
    lm1Cap05bb_odBoxOk 22 ⟨29, 30, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od22_8 :
    lm1Cap05bb_odBoxOk 22 ⟨30, 31, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od22_9 :
    lm1Cap05bb_odBoxOk 22 ⟨31, 33, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od22_10 :
    lm1Cap05bb_odBoxOk 22 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od22_11 :
    lm1Cap05bb_odBoxOk 22 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od22_12 :
    lm1Cap05bb_odBoxOk 22 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od22_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 22
      40 1 23 1 lm1Cap05bb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od22_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od23_0 :
    lm1Cap05bb_odBoxOk 23 ⟨48, 49, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od23_1 :
    lm1Cap05bb_odBoxOk 23 ⟨49, 50, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od23_2 :
    lm1Cap05bb_odBoxOk 23 ⟨25, 26, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od23_3 :
    lm1Cap05bb_odBoxOk 23 ⟨26, 27, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od23_4 :
    lm1Cap05bb_odBoxOk 23 ⟨27, 29, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od23_5 :
    lm1Cap05bb_odBoxOk 23 ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od23_6 :
    lm1Cap05bb_odBoxOk 23 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od23_7 :
    lm1Cap05bb_odBoxOk 23 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od23_8 :
    lm1Cap05bb_odBoxOk 23 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od23_9 :
    lm1Cap05bb_odBoxOk 23 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od23_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 23
      40 1 24 1 lm1Cap05bb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od23_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od24_0 :
    lm1Cap05bb_odBoxOk 24 ⟨50, 51, 2, 15, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od24_1 :
    lm1Cap05bb_odBoxOk 24 ⟨51, 52, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od24_2 :
    lm1Cap05bb_odBoxOk 24 ⟨26, 27, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od24_3 :
    lm1Cap05bb_odBoxOk 24 ⟨27, 28, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od24_4 :
    lm1Cap05bb_odBoxOk 24 ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od24_5 :
    lm1Cap05bb_odBoxOk 24 ⟨29, 30, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od24_6 :
    lm1Cap05bb_odBoxOk 24 ⟨30, 31, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od24_7 :
    lm1Cap05bb_odBoxOk 24 ⟨31, 32, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od24_8 :
    lm1Cap05bb_odBoxOk 24 ⟨32, 34, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od24_9 :
    lm1Cap05bb_odBoxOk 24 ⟨34, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od24_10 :
    lm1Cap05bb_odBoxOk 24 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od24_11 :
    lm1Cap05bb_odBoxOk 24 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od24_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 24
      40 1 25 1 lm1Cap05bb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od24_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od25_0 :
    lm1Cap05bb_odBoxOk 25 ⟨52, 53, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od25_1 :
    lm1Cap05bb_odBoxOk 25 ⟨53, 54, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od25_2 :
    lm1Cap05bb_odBoxOk 25 ⟨27, 28, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od25_3 :
    lm1Cap05bb_odBoxOk 25 ⟨28, 30, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od25_4 :
    lm1Cap05bb_odBoxOk 25 ⟨30, 32, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od25_5 :
    lm1Cap05bb_odBoxOk 25 ⟨32, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od25_6 :
    lm1Cap05bb_odBoxOk 25 ⟨34, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od25_7 :
    lm1Cap05bb_odBoxOk 25 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od25_8 :
    lm1Cap05bb_odBoxOk 25 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od25_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 25
      40 1 26 1 lm1Cap05bb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od26_0 :
    lm1Cap05bb_odBoxOk 26 ⟨54, 55, 2, 13, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od26_1 :
    lm1Cap05bb_odBoxOk 26 ⟨55, 56, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od26_2 :
    lm1Cap05bb_odBoxOk 26 ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od26_3 :
    lm1Cap05bb_odBoxOk 26 ⟨29, 30, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od26_4 :
    lm1Cap05bb_odBoxOk 26 ⟨30, 31, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od26_5 :
    lm1Cap05bb_odBoxOk 26 ⟨31, 32, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od26_6 :
    lm1Cap05bb_odBoxOk 26 ⟨32, 33, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od26_7 :
    lm1Cap05bb_odBoxOk 26 ⟨33, 35, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od26_8 :
    lm1Cap05bb_odBoxOk 26 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od26_9 :
    lm1Cap05bb_odBoxOk 26 ⟨74, 77, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od26_10 :
    lm1Cap05bb_odBoxOk 26 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od26_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 26
      40 1 27 1 lm1Cap05bb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od26_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05bb_od27_0 :
    lm1Cap05bb_odBoxOk 27 ⟨56, 57, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od27_1 :
    lm1Cap05bb_odBoxOk 27 ⟨57, 58, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od27_2 :
    lm1Cap05bb_odBoxOk 27 ⟨29, 30, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od27_3 :
    lm1Cap05bb_odBoxOk 27 ⟨30, 32, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od27_4 :
    lm1Cap05bb_odBoxOk 27 ⟨32, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od27_5 :
    lm1Cap05bb_odBoxOk 27 ⟨34, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od27_6 :
    lm1Cap05bb_odBoxOk 27 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05bb_od27_7 :
    lm1Cap05bb_odBoxOk 27 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05bb_od27_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05bb_pPos lm1Cap05bb_pNeg
      lm1Cap05bb_pPosCol lm1Cap05bb_pNegCol 4015 4024 9179 9200 8000 27
      40 1 28 1 lm1Cap05bb_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05bb_od27_7 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
