/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS32Core

/-!
# Single Spin Chunk 10 for `[0.5085, 0.5089] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [48..52]` for `ltS32` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS32_sp48_0 :
    ltS32_boxOk 48 ⟨392, 393, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_1 :
    ltS32_boxOk 48 ⟨393, 394, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_2 :
    ltS32_boxOk 48 ⟨197, 198, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_3 :
    ltS32_boxOk 48 ⟨198, 199, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_4 :
    ltS32_boxOk 48 ⟨199, 200, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_5 :
    ltS32_boxOk 48 ⟨200, 201, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_6 :
    ltS32_boxOk 48 ⟨201, 202, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_7 :
    ltS32_boxOk 48 ⟨202, 203, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_8 :
    ltS32_boxOk 48 ⟨203, 204, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_9 :
    ltS32_boxOk 48 ⟨102, 103, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_10 :
    ltS32_boxOk 48 ⟨103, 104, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_11 :
    ltS32_boxOk 48 ⟨104, 105, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_12 :
    ltS32_boxOk 48 ⟨105, 106, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_13 :
    ltS32_boxOk 48 ⟨106, 107, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_14 :
    ltS32_boxOk 48 ⟨107, 108, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_15 :
    ltS32_boxOk 48 ⟨108, 109, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_16 :
    ltS32_boxOk 48 ⟨109, 110, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_17 :
    ltS32_boxOk 48 ⟨110, 111, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_18 :
    ltS32_boxOk 48 ⟨111, 112, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_19 :
    ltS32_boxOk 48 ⟨112, 113, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_20 :
    ltS32_boxOk 48 ⟨113, 114, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_21 :
    ltS32_boxOk 48 ⟨114, 115, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_22 :
    ltS32_boxOk 48 ⟨115, 116, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_23 :
    ltS32_boxOk 48 ⟨116, 117, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_24 :
    ltS32_boxOk 48 ⟨117, 118, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_25 :
    ltS32_boxOk 48 ⟨118, 119, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_26 :
    ltS32_boxOk 48 ⟨119, 120, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_27 :
    ltS32_boxOk 48 ⟨120, 121, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_28 :
    ltS32_boxOk 48 ⟨121, 122, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_29 :
    ltS32_boxOk 48 ⟨122, 123, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_30 :
    ltS32_boxOk 48 ⟨123, 124, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_31 :
    ltS32_boxOk 48 ⟨124, 125, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_32 :
    ltS32_boxOk 48 ⟨125, 127, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_33 :
    ltS32_boxOk 48 ⟨127, 129, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_34 :
    ltS32_boxOk 48 ⟨129, 131, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_35 :
    ltS32_boxOk 48 ⟨131, 133, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_36 :
    ltS32_boxOk 48 ⟨133, 135, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_37 :
    ltS32_boxOk 48 ⟨135, 137, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_38 :
    ltS32_boxOk 48 ⟨137, 139, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_39 :
    ltS32_boxOk 48 ⟨139, 141, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp48_40 :
    ltS32_boxOk 48 ⟨141, 144, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS32_sp48_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      48 72 1 49 1 ltS32_sp48_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp48_40 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS32_sp50_0 :
    ltS32_boxOk 50 ⟨408, 409, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_1 :
    ltS32_boxOk 50 ⟨409, 410, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_2 :
    ltS32_boxOk 50 ⟨205, 206, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_3 :
    ltS32_boxOk 50 ⟨206, 207, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_4 :
    ltS32_boxOk 50 ⟨207, 208, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_5 :
    ltS32_boxOk 50 ⟨208, 209, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_6 :
    ltS32_boxOk 50 ⟨209, 210, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_7 :
    ltS32_boxOk 50 ⟨210, 211, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_8 :
    ltS32_boxOk 50 ⟨211, 213, 4, 10, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_9 :
    ltS32_boxOk 50 ⟨213, 215, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_10 :
    ltS32_boxOk 50 ⟨215, 217, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_11 :
    ltS32_boxOk 50 ⟨217, 219, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_12 :
    ltS32_boxOk 50 ⟨219, 221, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_13 :
    ltS32_boxOk 50 ⟨221, 223, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_14 :
    ltS32_boxOk 50 ⟨223, 225, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_15 :
    ltS32_boxOk 50 ⟨225, 227, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_16 :
    ltS32_boxOk 50 ⟨227, 229, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_17 :
    ltS32_boxOk 50 ⟨229, 231, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_18 :
    ltS32_boxOk 50 ⟨231, 233, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_19 :
    ltS32_boxOk 50 ⟨233, 235, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_20 :
    ltS32_boxOk 50 ⟨235, 237, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_21 :
    ltS32_boxOk 50 ⟨237, 239, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_22 :
    ltS32_boxOk 50 ⟨239, 241, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_23 :
    ltS32_boxOk 50 ⟨241, 243, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_24 :
    ltS32_boxOk 50 ⟨243, 245, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_25 :
    ltS32_boxOk 50 ⟨245, 247, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_26 :
    ltS32_boxOk 50 ⟨247, 249, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_27 :
    ltS32_boxOk 50 ⟨249, 251, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_28 :
    ltS32_boxOk 50 ⟨251, 253, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_29 :
    ltS32_boxOk 50 ⟨253, 255, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_30 :
    ltS32_boxOk 50 ⟨255, 257, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_31 :
    ltS32_boxOk 50 ⟨257, 261, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_32 :
    ltS32_boxOk 50 ⟨261, 265, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_33 :
    ltS32_boxOk 50 ⟨265, 269, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_34 :
    ltS32_boxOk 50 ⟨269, 273, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_35 :
    ltS32_boxOk 50 ⟨273, 277, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_36 :
    ltS32_boxOk 50 ⟨277, 281, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_37 :
    ltS32_boxOk 50 ⟨562, 569, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp50_38 :
    ltS32_boxOk 50 ⟨569, 576, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS32_sp50_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      50 72 1 51 1 ltS32_sp50_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp50_38 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS32_sp52_0 :
    ltS32_boxOk 52 ⟨424, 425, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_1 :
    ltS32_boxOk 52 ⟨425, 426, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_2 :
    ltS32_boxOk 52 ⟨213, 214, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_3 :
    ltS32_boxOk 52 ⟨214, 215, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_4 :
    ltS32_boxOk 52 ⟨215, 216, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_5 :
    ltS32_boxOk 52 ⟨216, 217, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_6 :
    ltS32_boxOk 52 ⟨217, 218, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_7 :
    ltS32_boxOk 52 ⟨218, 219, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_8 :
    ltS32_boxOk 52 ⟨219, 221, 4, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_9 :
    ltS32_boxOk 52 ⟨221, 223, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_10 :
    ltS32_boxOk 52 ⟨223, 225, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_11 :
    ltS32_boxOk 52 ⟨225, 227, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_12 :
    ltS32_boxOk 52 ⟨227, 229, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_13 :
    ltS32_boxOk 52 ⟨229, 231, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_14 :
    ltS32_boxOk 52 ⟨231, 233, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_15 :
    ltS32_boxOk 52 ⟨233, 235, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_16 :
    ltS32_boxOk 52 ⟨235, 237, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_17 :
    ltS32_boxOk 52 ⟨237, 239, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_18 :
    ltS32_boxOk 52 ⟨239, 241, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_19 :
    ltS32_boxOk 52 ⟨241, 243, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_20 :
    ltS32_boxOk 52 ⟨243, 245, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_21 :
    ltS32_boxOk 52 ⟨245, 247, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_22 :
    ltS32_boxOk 52 ⟨247, 249, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_23 :
    ltS32_boxOk 52 ⟨249, 251, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_24 :
    ltS32_boxOk 52 ⟨251, 253, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_25 :
    ltS32_boxOk 52 ⟨253, 255, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_26 :
    ltS32_boxOk 52 ⟨255, 257, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_27 :
    ltS32_boxOk 52 ⟨257, 259, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_28 :
    ltS32_boxOk 52 ⟨259, 261, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_29 :
    ltS32_boxOk 52 ⟨261, 263, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_30 :
    ltS32_boxOk 52 ⟨263, 265, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_31 :
    ltS32_boxOk 52 ⟨265, 269, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_32 :
    ltS32_boxOk 52 ⟨269, 273, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_33 :
    ltS32_boxOk 52 ⟨273, 277, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_34 :
    ltS32_boxOk 52 ⟨277, 281, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_35 :
    ltS32_boxOk 52 ⟨562, 569, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp52_36 :
    ltS32_boxOk 52 ⟨569, 576, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS32_sp52_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      52 72 1 53 1 ltS32_sp52_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp52_36 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
