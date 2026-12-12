/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS43Core

/-!
# Single Spin Chunk 7 for `[0.51125, 0.51185] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..24]` for `ltS43` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS43_sp18_0 :
    ltS43_boxOk 18 ⟨304, 305, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_1 :
    ltS43_boxOk 18 ⟨305, 306, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_2 :
    ltS43_boxOk 18 ⟨306, 307, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_3 :
    ltS43_boxOk 18 ⟨307, 308, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_4 :
    ltS43_boxOk 18 ⟨308, 309, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_5 :
    ltS43_boxOk 18 ⟨309, 311, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_6 :
    ltS43_boxOk 18 ⟨311, 313, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_7 :
    ltS43_boxOk 18 ⟨313, 315, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_8 :
    ltS43_boxOk 18 ⟨315, 317, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_9 :
    ltS43_boxOk 18 ⟨317, 319, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_10 :
    ltS43_boxOk 18 ⟨319, 321, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_11 :
    ltS43_boxOk 18 ⟨321, 323, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_12 :
    ltS43_boxOk 18 ⟨323, 325, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_13 :
    ltS43_boxOk 18 ⟨325, 327, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_14 :
    ltS43_boxOk 18 ⟨327, 329, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_15 :
    ltS43_boxOk 18 ⟨329, 331, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_16 :
    ltS43_boxOk 18 ⟨331, 333, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_17 :
    ltS43_boxOk 18 ⟨333, 337, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_18 :
    ltS43_boxOk 18 ⟨337, 341, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_19 :
    ltS43_boxOk 18 ⟨341, 345, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_20 :
    ltS43_boxOk 18 ⟨345, 349, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_21 :
    ltS43_boxOk 18 ⟨349, 353, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_22 :
    ltS43_boxOk 18 ⟨353, 357, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_23 :
    ltS43_boxOk 18 ⟨357, 361, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_24 :
    ltS43_boxOk 18 ⟨361, 365, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_25 :
    ltS43_boxOk 18 ⟨365, 369, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_26 :
    ltS43_boxOk 18 ⟨369, 373, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_27 :
    ltS43_boxOk 18 ⟨373, 377, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_28 :
    ltS43_boxOk 18 ⟨377, 381, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_29 :
    ltS43_boxOk 18 ⟨381, 389, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_30 :
    ltS43_boxOk 18 ⟨389, 397, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_31 :
    ltS43_boxOk 18 ⟨397, 405, 16, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_32 :
    ltS43_boxOk 18 ⟨405, 413, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_33 :
    ltS43_boxOk 18 ⟨413, 421, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_34 :
    ltS43_boxOk 18 ⟨421, 429, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_35 :
    ltS43_boxOk 18 ⟨429, 437, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_36 :
    ltS43_boxOk 18 ⟨437, 445, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_37 :
    ltS43_boxOk 18 ⟨445, 453, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_38 :
    ltS43_boxOk 18 ⟨453, 461, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_39 :
    ltS43_boxOk 18 ⟨461, 469, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_40 :
    ltS43_boxOk 18 ⟨469, 485, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_41 :
    ltS43_boxOk 18 ⟨485, 501, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_42 :
    ltS43_boxOk 18 ⟨501, 517, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_43 :
    ltS43_boxOk 18 ⟨517, 533, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_44 :
    ltS43_boxOk 18 ⟨533, 549, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_45 :
    ltS43_boxOk 18 ⟨549, 565, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_46 :
    ltS43_boxOk 18 ⟨565, 581, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_47 :
    ltS43_boxOk 18 ⟨581, 597, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_48 :
    ltS43_boxOk 18 ⟨597, 613, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_49 :
    ltS43_boxOk 18 ⟨613, 629, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_50 :
    ltS43_boxOk 18 ⟨629, 645, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_51 :
    ltS43_boxOk 18 ⟨645, 677, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_52 :
    ltS43_boxOk 18 ⟨677, 709, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_53 :
    ltS43_boxOk 18 ⟨709, 741, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_54 :
    ltS43_boxOk 18 ⟨741, 773, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_55 :
    ltS43_boxOk 18 ⟨773, 805, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_56 :
    ltS43_boxOk 18 ⟨805, 837, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_57 :
    ltS43_boxOk 18 ⟨837, 869, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_58 :
    ltS43_boxOk 18 ⟨869, 901, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_59 :
    ltS43_boxOk 18 ⟨1802, 1861, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp18_60 :
    ltS43_boxOk 18 ⟨1861, 1920, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS43_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      18 60 1 19 1 ltS43_sp18_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp18_60 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS43_sp20_0 :
    ltS43_boxOk 20 ⟨168, 169, 8, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_1 :
    ltS43_boxOk 20 ⟨169, 170, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_2 :
    ltS43_boxOk 20 ⟨170, 171, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_3 :
    ltS43_boxOk 20 ⟨171, 172, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_4 :
    ltS43_boxOk 20 ⟨172, 173, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_5 :
    ltS43_boxOk 20 ⟨173, 174, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_6 :
    ltS43_boxOk 20 ⟨174, 175, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_7 :
    ltS43_boxOk 20 ⟨175, 176, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_8 :
    ltS43_boxOk 20 ⟨176, 177, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_9 :
    ltS43_boxOk 20 ⟨177, 178, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_10 :
    ltS43_boxOk 20 ⟨178, 179, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_11 :
    ltS43_boxOk 20 ⟨179, 181, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_12 :
    ltS43_boxOk 20 ⟨181, 183, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_13 :
    ltS43_boxOk 20 ⟨183, 185, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_14 :
    ltS43_boxOk 20 ⟨185, 187, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_15 :
    ltS43_boxOk 20 ⟨187, 189, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_16 :
    ltS43_boxOk 20 ⟨189, 191, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_17 :
    ltS43_boxOk 20 ⟨191, 193, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_18 :
    ltS43_boxOk 20 ⟨193, 195, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_19 :
    ltS43_boxOk 20 ⟨195, 197, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_20 :
    ltS43_boxOk 20 ⟨197, 199, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_21 :
    ltS43_boxOk 20 ⟨199, 201, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_22 :
    ltS43_boxOk 20 ⟨201, 205, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_23 :
    ltS43_boxOk 20 ⟨205, 209, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_24 :
    ltS43_boxOk 20 ⟨209, 213, 8, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_25 :
    ltS43_boxOk 20 ⟨213, 217, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_26 :
    ltS43_boxOk 20 ⟨217, 221, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_27 :
    ltS43_boxOk 20 ⟨221, 225, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_28 :
    ltS43_boxOk 20 ⟨225, 229, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_29 :
    ltS43_boxOk 20 ⟨229, 233, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_30 :
    ltS43_boxOk 20 ⟨233, 237, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_31 :
    ltS43_boxOk 20 ⟨237, 241, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_32 :
    ltS43_boxOk 20 ⟨241, 245, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_33 :
    ltS43_boxOk 20 ⟨245, 253, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_34 :
    ltS43_boxOk 20 ⟨253, 261, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_35 :
    ltS43_boxOk 20 ⟨261, 269, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_36 :
    ltS43_boxOk 20 ⟨269, 277, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_37 :
    ltS43_boxOk 20 ⟨277, 285, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_38 :
    ltS43_boxOk 20 ⟨285, 293, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_39 :
    ltS43_boxOk 20 ⟨293, 301, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_40 :
    ltS43_boxOk 20 ⟨301, 309, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_41 :
    ltS43_boxOk 20 ⟨309, 317, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_42 :
    ltS43_boxOk 20 ⟨317, 325, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_43 :
    ltS43_boxOk 20 ⟨325, 333, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_44 :
    ltS43_boxOk 20 ⟨333, 349, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_45 :
    ltS43_boxOk 20 ⟨349, 365, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_46 :
    ltS43_boxOk 20 ⟨365, 381, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_47 :
    ltS43_boxOk 20 ⟨381, 397, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_48 :
    ltS43_boxOk 20 ⟨397, 413, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_49 :
    ltS43_boxOk 20 ⟨413, 429, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_50 :
    ltS43_boxOk 20 ⟨429, 445, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_51 :
    ltS43_boxOk 20 ⟨445, 461, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp20_52 :
    ltS43_boxOk 20 ⟨461, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS43_sp20_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      20 60 1 21 1 ltS43_sp20_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp20_52 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS43_sp22_0 :
    ltS43_boxOk 22 ⟨184, 185, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_1 :
    ltS43_boxOk 22 ⟨185, 186, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_2 :
    ltS43_boxOk 22 ⟨186, 187, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_3 :
    ltS43_boxOk 22 ⟨187, 188, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_4 :
    ltS43_boxOk 22 ⟨188, 189, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_5 :
    ltS43_boxOk 22 ⟨189, 190, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_6 :
    ltS43_boxOk 22 ⟨190, 191, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_7 :
    ltS43_boxOk 22 ⟨191, 192, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_8 :
    ltS43_boxOk 22 ⟨96, 97, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_9 :
    ltS43_boxOk 22 ⟨97, 98, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_10 :
    ltS43_boxOk 22 ⟨98, 99, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_11 :
    ltS43_boxOk 22 ⟨99, 100, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_12 :
    ltS43_boxOk 22 ⟨100, 101, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_13 :
    ltS43_boxOk 22 ⟨101, 102, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_14 :
    ltS43_boxOk 22 ⟨102, 103, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_15 :
    ltS43_boxOk 22 ⟨103, 104, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_16 :
    ltS43_boxOk 22 ⟨104, 105, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_17 :
    ltS43_boxOk 22 ⟨105, 106, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_18 :
    ltS43_boxOk 22 ⟨106, 107, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_19 :
    ltS43_boxOk 22 ⟨107, 109, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_20 :
    ltS43_boxOk 22 ⟨109, 111, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_21 :
    ltS43_boxOk 22 ⟨111, 113, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_22 :
    ltS43_boxOk 22 ⟨113, 115, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_23 :
    ltS43_boxOk 22 ⟨115, 117, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_24 :
    ltS43_boxOk 22 ⟨117, 119, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_25 :
    ltS43_boxOk 22 ⟨119, 121, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_26 :
    ltS43_boxOk 22 ⟨121, 123, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_27 :
    ltS43_boxOk 22 ⟨123, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_28 :
    ltS43_boxOk 22 ⟨125, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_29 :
    ltS43_boxOk 22 ⟨127, 129, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_30 :
    ltS43_boxOk 22 ⟨129, 133, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_31 :
    ltS43_boxOk 22 ⟨133, 137, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_32 :
    ltS43_boxOk 22 ⟨137, 141, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_33 :
    ltS43_boxOk 22 ⟨141, 145, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_34 :
    ltS43_boxOk 22 ⟨145, 149, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_35 :
    ltS43_boxOk 22 ⟨149, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_36 :
    ltS43_boxOk 22 ⟨153, 157, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_37 :
    ltS43_boxOk 22 ⟨157, 161, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_38 :
    ltS43_boxOk 22 ⟨161, 165, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_39 :
    ltS43_boxOk 22 ⟨165, 169, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_40 :
    ltS43_boxOk 22 ⟨169, 177, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_41 :
    ltS43_boxOk 22 ⟨177, 185, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_42 :
    ltS43_boxOk 22 ⟨185, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_43 :
    ltS43_boxOk 22 ⟨193, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_44 :
    ltS43_boxOk 22 ⟨201, 209, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_45 :
    ltS43_boxOk 22 ⟨209, 217, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_46 :
    ltS43_boxOk 22 ⟨217, 225, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_47 :
    ltS43_boxOk 22 ⟨450, 465, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp22_48 :
    ltS43_boxOk 22 ⟨465, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS43_sp22_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      22 60 1 23 1 ltS43_sp22_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp22_48 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS43_sp24_0 :
    ltS43_boxOk 24 ⟨200, 201, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_1 :
    ltS43_boxOk 24 ⟨201, 202, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_2 :
    ltS43_boxOk 24 ⟨202, 203, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_3 :
    ltS43_boxOk 24 ⟨203, 204, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_4 :
    ltS43_boxOk 24 ⟨204, 205, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_5 :
    ltS43_boxOk 24 ⟨205, 207, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_6 :
    ltS43_boxOk 24 ⟨207, 209, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_7 :
    ltS43_boxOk 24 ⟨209, 211, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_8 :
    ltS43_boxOk 24 ⟨211, 213, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_9 :
    ltS43_boxOk 24 ⟨213, 215, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_10 :
    ltS43_boxOk 24 ⟨215, 217, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_11 :
    ltS43_boxOk 24 ⟨217, 219, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_12 :
    ltS43_boxOk 24 ⟨219, 221, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_13 :
    ltS43_boxOk 24 ⟨221, 223, 8, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_14 :
    ltS43_boxOk 24 ⟨223, 225, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_15 :
    ltS43_boxOk 24 ⟨225, 229, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_16 :
    ltS43_boxOk 24 ⟨229, 233, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_17 :
    ltS43_boxOk 24 ⟨233, 237, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_18 :
    ltS43_boxOk 24 ⟨237, 241, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_19 :
    ltS43_boxOk 24 ⟨241, 245, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_20 :
    ltS43_boxOk 24 ⟨245, 249, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_21 :
    ltS43_boxOk 24 ⟨249, 253, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_22 :
    ltS43_boxOk 24 ⟨253, 257, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_23 :
    ltS43_boxOk 24 ⟨257, 261, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_24 :
    ltS43_boxOk 24 ⟨261, 265, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_25 :
    ltS43_boxOk 24 ⟨265, 269, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_26 :
    ltS43_boxOk 24 ⟨269, 277, 8, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_27 :
    ltS43_boxOk 24 ⟨277, 285, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_28 :
    ltS43_boxOk 24 ⟨285, 293, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_29 :
    ltS43_boxOk 24 ⟨293, 301, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_30 :
    ltS43_boxOk 24 ⟨301, 309, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_31 :
    ltS43_boxOk 24 ⟨309, 317, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_32 :
    ltS43_boxOk 24 ⟨317, 325, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_33 :
    ltS43_boxOk 24 ⟨325, 333, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_34 :
    ltS43_boxOk 24 ⟨333, 341, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_35 :
    ltS43_boxOk 24 ⟨341, 349, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_36 :
    ltS43_boxOk 24 ⟨349, 365, 8, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_37 :
    ltS43_boxOk 24 ⟨365, 381, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_38 :
    ltS43_boxOk 24 ⟨381, 397, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_39 :
    ltS43_boxOk 24 ⟨397, 413, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_40 :
    ltS43_boxOk 24 ⟨413, 429, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_41 :
    ltS43_boxOk 24 ⟨429, 445, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_42 :
    ltS43_boxOk 24 ⟨445, 461, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp24_43 :
    ltS43_boxOk 24 ⟨461, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS43_sp24_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      24 60 1 25 1 ltS43_sp24_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp24_43 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
