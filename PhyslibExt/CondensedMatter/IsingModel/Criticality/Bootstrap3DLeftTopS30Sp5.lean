/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS30Core

/-!
# Single Spin Chunk 5 for `[0.5060, 0.5075] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..20]` for `ltS30` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS30_sp16_0 :
    ltS30_boxOk 16 ⟨272, 273, 16, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_1 :
    ltS30_boxOk 16 ⟨273, 275, 16, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_2 :
    ltS30_boxOk 16 ⟨275, 277, 16, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_3 :
    ltS30_boxOk 16 ⟨277, 279, 16, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_4 :
    ltS30_boxOk 16 ⟨279, 281, 16, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_5 :
    ltS30_boxOk 16 ⟨281, 285, 16, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_6 :
    ltS30_boxOk 16 ⟨285, 289, 16, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_7 :
    ltS30_boxOk 16 ⟨289, 293, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_8 :
    ltS30_boxOk 16 ⟨293, 297, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_9 :
    ltS30_boxOk 16 ⟨297, 301, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_10 :
    ltS30_boxOk 16 ⟨301, 305, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_11 :
    ltS30_boxOk 16 ⟨305, 309, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_12 :
    ltS30_boxOk 16 ⟨309, 313, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_13 :
    ltS30_boxOk 16 ⟨313, 317, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_14 :
    ltS30_boxOk 16 ⟨317, 321, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_15 :
    ltS30_boxOk 16 ⟨321, 325, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_16 :
    ltS30_boxOk 16 ⟨325, 329, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_17 :
    ltS30_boxOk 16 ⟨329, 333, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_18 :
    ltS30_boxOk 16 ⟨333, 337, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_19 :
    ltS30_boxOk 16 ⟨337, 341, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_20 :
    ltS30_boxOk 16 ⟨341, 345, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_21 :
    ltS30_boxOk 16 ⟨345, 349, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_22 :
    ltS30_boxOk 16 ⟨349, 353, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_23 :
    ltS30_boxOk 16 ⟨353, 361, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_24 :
    ltS30_boxOk 16 ⟨361, 369, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_25 :
    ltS30_boxOk 16 ⟨369, 377, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_26 :
    ltS30_boxOk 16 ⟨377, 385, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_27 :
    ltS30_boxOk 16 ⟨385, 393, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_28 :
    ltS30_boxOk 16 ⟨393, 401, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_29 :
    ltS30_boxOk 16 ⟨401, 409, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_30 :
    ltS30_boxOk 16 ⟨409, 417, 16, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_31 :
    ltS30_boxOk 16 ⟨417, 425, 16, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_32 :
    ltS30_boxOk 16 ⟨425, 433, 16, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_33 :
    ltS30_boxOk 16 ⟨433, 441, 16, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_34 :
    ltS30_boxOk 16 ⟨441, 449, 16, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_35 :
    ltS30_boxOk 16 ⟨449, 457, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_36 :
    ltS30_boxOk 16 ⟨457, 473, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_37 :
    ltS30_boxOk 16 ⟨473, 489, 16, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_38 :
    ltS30_boxOk 16 ⟨489, 505, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_39 :
    ltS30_boxOk 16 ⟨505, 521, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_40 :
    ltS30_boxOk 16 ⟨521, 537, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_41 :
    ltS30_boxOk 16 ⟨537, 553, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_42 :
    ltS30_boxOk 16 ⟨553, 569, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_43 :
    ltS30_boxOk 16 ⟨569, 585, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_44 :
    ltS30_boxOk 16 ⟨585, 601, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_45 :
    ltS30_boxOk 16 ⟨601, 617, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_46 :
    ltS30_boxOk 16 ⟨617, 633, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_47 :
    ltS30_boxOk 16 ⟨633, 665, 16, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_48 :
    ltS30_boxOk 16 ⟨665, 697, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_49 :
    ltS30_boxOk 16 ⟨697, 729, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_50 :
    ltS30_boxOk 16 ⟨729, 761, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_51 :
    ltS30_boxOk 16 ⟨761, 793, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_52 :
    ltS30_boxOk 16 ⟨793, 825, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_53 :
    ltS30_boxOk 16 ⟨825, 857, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_54 :
    ltS30_boxOk 16 ⟨857, 889, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_55 :
    ltS30_boxOk 16 ⟨889, 921, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_56 :
    ltS30_boxOk 16 ⟨921, 953, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_57 :
    ltS30_boxOk 16 ⟨953, 985, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_58 :
    ltS30_boxOk 16 ⟨985, 1049, 16, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_59 :
    ltS30_boxOk 16 ⟨2098, 2201, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp16_60 :
    ltS30_boxOk 16 ⟨2201, 2304, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS30_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      16 72 1 17 1 ltS30_sp16_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp16_60 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS30_sp18_0 :
    ltS30_boxOk 18 ⟨304, 305, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_1 :
    ltS30_boxOk 18 ⟨305, 307, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_2 :
    ltS30_boxOk 18 ⟨307, 309, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_3 :
    ltS30_boxOk 18 ⟨309, 311, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_4 :
    ltS30_boxOk 18 ⟨311, 313, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_5 :
    ltS30_boxOk 18 ⟨313, 317, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_6 :
    ltS30_boxOk 18 ⟨317, 321, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_7 :
    ltS30_boxOk 18 ⟨321, 325, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_8 :
    ltS30_boxOk 18 ⟨325, 329, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_9 :
    ltS30_boxOk 18 ⟨329, 333, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_10 :
    ltS30_boxOk 18 ⟨333, 337, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_11 :
    ltS30_boxOk 18 ⟨337, 341, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_12 :
    ltS30_boxOk 18 ⟨341, 345, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_13 :
    ltS30_boxOk 18 ⟨345, 349, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_14 :
    ltS30_boxOk 18 ⟨349, 353, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_15 :
    ltS30_boxOk 18 ⟨353, 357, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_16 :
    ltS30_boxOk 18 ⟨357, 361, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_17 :
    ltS30_boxOk 18 ⟨361, 365, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_18 :
    ltS30_boxOk 18 ⟨365, 369, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_19 :
    ltS30_boxOk 18 ⟨369, 373, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_20 :
    ltS30_boxOk 18 ⟨373, 381, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_21 :
    ltS30_boxOk 18 ⟨381, 389, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_22 :
    ltS30_boxOk 18 ⟨389, 397, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_23 :
    ltS30_boxOk 18 ⟨397, 405, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_24 :
    ltS30_boxOk 18 ⟨405, 413, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_25 :
    ltS30_boxOk 18 ⟨413, 421, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_26 :
    ltS30_boxOk 18 ⟨421, 429, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_27 :
    ltS30_boxOk 18 ⟨429, 437, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_28 :
    ltS30_boxOk 18 ⟨437, 445, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_29 :
    ltS30_boxOk 18 ⟨445, 453, 16, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_30 :
    ltS30_boxOk 18 ⟨453, 461, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_31 :
    ltS30_boxOk 18 ⟨461, 469, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_32 :
    ltS30_boxOk 18 ⟨469, 477, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_33 :
    ltS30_boxOk 18 ⟨477, 485, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_34 :
    ltS30_boxOk 18 ⟨485, 493, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_35 :
    ltS30_boxOk 18 ⟨493, 509, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_36 :
    ltS30_boxOk 18 ⟨509, 525, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_37 :
    ltS30_boxOk 18 ⟨525, 541, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_38 :
    ltS30_boxOk 18 ⟨541, 557, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_39 :
    ltS30_boxOk 18 ⟨557, 573, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_40 :
    ltS30_boxOk 18 ⟨573, 589, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_41 :
    ltS30_boxOk 18 ⟨589, 605, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_42 :
    ltS30_boxOk 18 ⟨605, 621, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_43 :
    ltS30_boxOk 18 ⟨621, 637, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_44 :
    ltS30_boxOk 18 ⟨637, 653, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_45 :
    ltS30_boxOk 18 ⟨653, 685, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_46 :
    ltS30_boxOk 18 ⟨685, 717, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_47 :
    ltS30_boxOk 18 ⟨717, 749, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_48 :
    ltS30_boxOk 18 ⟨749, 781, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_49 :
    ltS30_boxOk 18 ⟨781, 813, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_50 :
    ltS30_boxOk 18 ⟨813, 845, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_51 :
    ltS30_boxOk 18 ⟨845, 877, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_52 :
    ltS30_boxOk 18 ⟨877, 909, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_53 :
    ltS30_boxOk 18 ⟨909, 941, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_54 :
    ltS30_boxOk 18 ⟨941, 973, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_55 :
    ltS30_boxOk 18 ⟨973, 1005, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_56 :
    ltS30_boxOk 18 ⟨1005, 1069, 16, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_57 :
    ltS30_boxOk 18 ⟨2138, 2221, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp18_58 :
    ltS30_boxOk 18 ⟨2221, 2304, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS30_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      18 72 1 19 1 ltS30_sp18_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp18_58 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS30_sp20_0 :
    ltS30_boxOk 20 ⟨336, 337, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_1 :
    ltS30_boxOk 20 ⟨337, 339, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_2 :
    ltS30_boxOk 20 ⟨339, 341, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_3 :
    ltS30_boxOk 20 ⟨341, 343, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_4 :
    ltS30_boxOk 20 ⟨343, 347, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_5 :
    ltS30_boxOk 20 ⟨347, 351, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_6 :
    ltS30_boxOk 20 ⟨351, 355, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_7 :
    ltS30_boxOk 20 ⟨355, 359, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_8 :
    ltS30_boxOk 20 ⟨359, 363, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_9 :
    ltS30_boxOk 20 ⟨363, 367, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_10 :
    ltS30_boxOk 20 ⟨367, 371, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_11 :
    ltS30_boxOk 20 ⟨371, 375, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_12 :
    ltS30_boxOk 20 ⟨375, 379, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_13 :
    ltS30_boxOk 20 ⟨379, 383, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_14 :
    ltS30_boxOk 20 ⟨383, 387, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_15 :
    ltS30_boxOk 20 ⟨387, 391, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_16 :
    ltS30_boxOk 20 ⟨391, 395, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_17 :
    ltS30_boxOk 20 ⟨395, 403, 16, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_18 :
    ltS30_boxOk 20 ⟨403, 411, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_19 :
    ltS30_boxOk 20 ⟨411, 419, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_20 :
    ltS30_boxOk 20 ⟨419, 427, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_21 :
    ltS30_boxOk 20 ⟨427, 435, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_22 :
    ltS30_boxOk 20 ⟨435, 443, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_23 :
    ltS30_boxOk 20 ⟨443, 451, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_24 :
    ltS30_boxOk 20 ⟨451, 459, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_25 :
    ltS30_boxOk 20 ⟨459, 467, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_26 :
    ltS30_boxOk 20 ⟨467, 475, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_27 :
    ltS30_boxOk 20 ⟨475, 483, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_28 :
    ltS30_boxOk 20 ⟨483, 491, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_29 :
    ltS30_boxOk 20 ⟨491, 499, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_30 :
    ltS30_boxOk 20 ⟨499, 507, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_31 :
    ltS30_boxOk 20 ⟨507, 515, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_32 :
    ltS30_boxOk 20 ⟨515, 523, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_33 :
    ltS30_boxOk 20 ⟨523, 539, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_34 :
    ltS30_boxOk 20 ⟨539, 555, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_35 :
    ltS30_boxOk 20 ⟨555, 571, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_36 :
    ltS30_boxOk 20 ⟨571, 587, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_37 :
    ltS30_boxOk 20 ⟨587, 603, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_38 :
    ltS30_boxOk 20 ⟨603, 619, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_39 :
    ltS30_boxOk 20 ⟨619, 635, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_40 :
    ltS30_boxOk 20 ⟨635, 651, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_41 :
    ltS30_boxOk 20 ⟨651, 667, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_42 :
    ltS30_boxOk 20 ⟨667, 683, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_43 :
    ltS30_boxOk 20 ⟨683, 715, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_44 :
    ltS30_boxOk 20 ⟨715, 747, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_45 :
    ltS30_boxOk 20 ⟨747, 779, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_46 :
    ltS30_boxOk 20 ⟨779, 811, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_47 :
    ltS30_boxOk 20 ⟨811, 843, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_48 :
    ltS30_boxOk 20 ⟨843, 875, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_49 :
    ltS30_boxOk 20 ⟨875, 907, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_50 :
    ltS30_boxOk 20 ⟨907, 939, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_51 :
    ltS30_boxOk 20 ⟨939, 971, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_52 :
    ltS30_boxOk 20 ⟨971, 1003, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_53 :
    ltS30_boxOk 20 ⟨1003, 1035, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_54 :
    ltS30_boxOk 20 ⟨1035, 1099, 16, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp20_55 :
    ltS30_boxOk 20 ⟨1099, 1152, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS30_sp20_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      20 72 1 21 1 ltS30_sp20_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp20_55 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
