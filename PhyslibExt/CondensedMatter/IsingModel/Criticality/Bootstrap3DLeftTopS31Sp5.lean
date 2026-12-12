/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS31Core

/-!
# Single Spin Chunk 5 for `[0.5075, 0.5085] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..22]` for `ltS31` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS31_sp18_0 :
    ltS31_boxOk 18 ⟨304, 305, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_1 :
    ltS31_boxOk 18 ⟨305, 307, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_2 :
    ltS31_boxOk 18 ⟨307, 309, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_3 :
    ltS31_boxOk 18 ⟨309, 311, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_4 :
    ltS31_boxOk 18 ⟨311, 313, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_5 :
    ltS31_boxOk 18 ⟨313, 317, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_6 :
    ltS31_boxOk 18 ⟨317, 321, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_7 :
    ltS31_boxOk 18 ⟨321, 325, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_8 :
    ltS31_boxOk 18 ⟨325, 329, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_9 :
    ltS31_boxOk 18 ⟨329, 333, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_10 :
    ltS31_boxOk 18 ⟨333, 337, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_11 :
    ltS31_boxOk 18 ⟨337, 341, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_12 :
    ltS31_boxOk 18 ⟨341, 345, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_13 :
    ltS31_boxOk 18 ⟨345, 349, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_14 :
    ltS31_boxOk 18 ⟨349, 353, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_15 :
    ltS31_boxOk 18 ⟨353, 357, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_16 :
    ltS31_boxOk 18 ⟨357, 361, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_17 :
    ltS31_boxOk 18 ⟨361, 365, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_18 :
    ltS31_boxOk 18 ⟨365, 369, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_19 :
    ltS31_boxOk 18 ⟨369, 373, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_20 :
    ltS31_boxOk 18 ⟨373, 381, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_21 :
    ltS31_boxOk 18 ⟨381, 389, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_22 :
    ltS31_boxOk 18 ⟨389, 397, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_23 :
    ltS31_boxOk 18 ⟨397, 405, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_24 :
    ltS31_boxOk 18 ⟨405, 413, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_25 :
    ltS31_boxOk 18 ⟨413, 421, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_26 :
    ltS31_boxOk 18 ⟨421, 429, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_27 :
    ltS31_boxOk 18 ⟨429, 437, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_28 :
    ltS31_boxOk 18 ⟨437, 445, 16, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_29 :
    ltS31_boxOk 18 ⟨445, 453, 16, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_30 :
    ltS31_boxOk 18 ⟨453, 461, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_31 :
    ltS31_boxOk 18 ⟨461, 469, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_32 :
    ltS31_boxOk 18 ⟨469, 477, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_33 :
    ltS31_boxOk 18 ⟨477, 485, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_34 :
    ltS31_boxOk 18 ⟨485, 493, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_35 :
    ltS31_boxOk 18 ⟨493, 509, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_36 :
    ltS31_boxOk 18 ⟨509, 525, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_37 :
    ltS31_boxOk 18 ⟨525, 541, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_38 :
    ltS31_boxOk 18 ⟨541, 557, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_39 :
    ltS31_boxOk 18 ⟨557, 573, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_40 :
    ltS31_boxOk 18 ⟨573, 589, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_41 :
    ltS31_boxOk 18 ⟨589, 605, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_42 :
    ltS31_boxOk 18 ⟨605, 621, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_43 :
    ltS31_boxOk 18 ⟨621, 637, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_44 :
    ltS31_boxOk 18 ⟨637, 653, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_45 :
    ltS31_boxOk 18 ⟨653, 685, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_46 :
    ltS31_boxOk 18 ⟨685, 717, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_47 :
    ltS31_boxOk 18 ⟨717, 749, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_48 :
    ltS31_boxOk 18 ⟨749, 781, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_49 :
    ltS31_boxOk 18 ⟨781, 813, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_50 :
    ltS31_boxOk 18 ⟨813, 845, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_51 :
    ltS31_boxOk 18 ⟨845, 877, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_52 :
    ltS31_boxOk 18 ⟨877, 909, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_53 :
    ltS31_boxOk 18 ⟨909, 941, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_54 :
    ltS31_boxOk 18 ⟨941, 973, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_55 :
    ltS31_boxOk 18 ⟨973, 1005, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_56 :
    ltS31_boxOk 18 ⟨1005, 1069, 16, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_57 :
    ltS31_boxOk 18 ⟨2138, 2221, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp18_58 :
    ltS31_boxOk 18 ⟨2221, 2304, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS31_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      18 72 1 19 1 ltS31_sp18_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp18_58 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS31_sp20_0 :
    ltS31_boxOk 20 ⟨336, 337, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_1 :
    ltS31_boxOk 20 ⟨337, 339, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_2 :
    ltS31_boxOk 20 ⟨339, 341, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_3 :
    ltS31_boxOk 20 ⟨341, 343, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_4 :
    ltS31_boxOk 20 ⟨343, 347, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_5 :
    ltS31_boxOk 20 ⟨347, 351, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_6 :
    ltS31_boxOk 20 ⟨351, 355, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_7 :
    ltS31_boxOk 20 ⟨355, 359, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_8 :
    ltS31_boxOk 20 ⟨359, 363, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_9 :
    ltS31_boxOk 20 ⟨363, 367, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_10 :
    ltS31_boxOk 20 ⟨367, 371, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_11 :
    ltS31_boxOk 20 ⟨371, 375, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_12 :
    ltS31_boxOk 20 ⟨375, 379, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_13 :
    ltS31_boxOk 20 ⟨379, 383, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_14 :
    ltS31_boxOk 20 ⟨383, 387, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_15 :
    ltS31_boxOk 20 ⟨387, 391, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_16 :
    ltS31_boxOk 20 ⟨391, 395, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_17 :
    ltS31_boxOk 20 ⟨395, 399, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_18 :
    ltS31_boxOk 20 ⟨399, 407, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_19 :
    ltS31_boxOk 20 ⟨407, 415, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_20 :
    ltS31_boxOk 20 ⟨415, 423, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_21 :
    ltS31_boxOk 20 ⟨423, 431, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_22 :
    ltS31_boxOk 20 ⟨431, 439, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_23 :
    ltS31_boxOk 20 ⟨439, 447, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_24 :
    ltS31_boxOk 20 ⟨447, 455, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_25 :
    ltS31_boxOk 20 ⟨455, 463, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_26 :
    ltS31_boxOk 20 ⟨463, 471, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_27 :
    ltS31_boxOk 20 ⟨471, 479, 16, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_28 :
    ltS31_boxOk 20 ⟨479, 487, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_29 :
    ltS31_boxOk 20 ⟨487, 495, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_30 :
    ltS31_boxOk 20 ⟨495, 503, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_31 :
    ltS31_boxOk 20 ⟨503, 511, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_32 :
    ltS31_boxOk 20 ⟨511, 519, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_33 :
    ltS31_boxOk 20 ⟨519, 527, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_34 :
    ltS31_boxOk 20 ⟨527, 543, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_35 :
    ltS31_boxOk 20 ⟨543, 559, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_36 :
    ltS31_boxOk 20 ⟨559, 575, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_37 :
    ltS31_boxOk 20 ⟨575, 591, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_38 :
    ltS31_boxOk 20 ⟨591, 607, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_39 :
    ltS31_boxOk 20 ⟨607, 623, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_40 :
    ltS31_boxOk 20 ⟨623, 639, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_41 :
    ltS31_boxOk 20 ⟨639, 655, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_42 :
    ltS31_boxOk 20 ⟨655, 671, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_43 :
    ltS31_boxOk 20 ⟨671, 687, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_44 :
    ltS31_boxOk 20 ⟨687, 719, 16, 15, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_45 :
    ltS31_boxOk 20 ⟨719, 751, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_46 :
    ltS31_boxOk 20 ⟨751, 783, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_47 :
    ltS31_boxOk 20 ⟨783, 815, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_48 :
    ltS31_boxOk 20 ⟨815, 847, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_49 :
    ltS31_boxOk 20 ⟨847, 879, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_50 :
    ltS31_boxOk 20 ⟨879, 911, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_51 :
    ltS31_boxOk 20 ⟨911, 943, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_52 :
    ltS31_boxOk 20 ⟨943, 975, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_53 :
    ltS31_boxOk 20 ⟨975, 1007, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_54 :
    ltS31_boxOk 20 ⟨1007, 1039, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_55 :
    ltS31_boxOk 20 ⟨1039, 1103, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp20_56 :
    ltS31_boxOk 20 ⟨1103, 1152, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS31_sp20_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      20 72 1 21 1 ltS31_sp20_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp20_56 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS31_sp22_0 :
    ltS31_boxOk 22 ⟨368, 369, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_1 :
    ltS31_boxOk 22 ⟨369, 371, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_2 :
    ltS31_boxOk 22 ⟨371, 373, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_3 :
    ltS31_boxOk 22 ⟨373, 375, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_4 :
    ltS31_boxOk 22 ⟨375, 379, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_5 :
    ltS31_boxOk 22 ⟨379, 383, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_6 :
    ltS31_boxOk 22 ⟨383, 387, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_7 :
    ltS31_boxOk 22 ⟨387, 391, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_8 :
    ltS31_boxOk 22 ⟨391, 395, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_9 :
    ltS31_boxOk 22 ⟨395, 399, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_10 :
    ltS31_boxOk 22 ⟨399, 403, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_11 :
    ltS31_boxOk 22 ⟨403, 407, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_12 :
    ltS31_boxOk 22 ⟨407, 411, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_13 :
    ltS31_boxOk 22 ⟨411, 415, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_14 :
    ltS31_boxOk 22 ⟨415, 419, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_15 :
    ltS31_boxOk 22 ⟨419, 423, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_16 :
    ltS31_boxOk 22 ⟨423, 431, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_17 :
    ltS31_boxOk 22 ⟨431, 439, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_18 :
    ltS31_boxOk 22 ⟨439, 447, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_19 :
    ltS31_boxOk 22 ⟨447, 455, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_20 :
    ltS31_boxOk 22 ⟨455, 463, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_21 :
    ltS31_boxOk 22 ⟨463, 471, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_22 :
    ltS31_boxOk 22 ⟨471, 479, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_23 :
    ltS31_boxOk 22 ⟨479, 487, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_24 :
    ltS31_boxOk 22 ⟨487, 495, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_25 :
    ltS31_boxOk 22 ⟨495, 503, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_26 :
    ltS31_boxOk 22 ⟨503, 511, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_27 :
    ltS31_boxOk 22 ⟨511, 519, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_28 :
    ltS31_boxOk 22 ⟨519, 527, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_29 :
    ltS31_boxOk 22 ⟨527, 535, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_30 :
    ltS31_boxOk 22 ⟨535, 543, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_31 :
    ltS31_boxOk 22 ⟨543, 551, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_32 :
    ltS31_boxOk 22 ⟨551, 559, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_33 :
    ltS31_boxOk 22 ⟨559, 575, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_34 :
    ltS31_boxOk 22 ⟨575, 591, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_35 :
    ltS31_boxOk 22 ⟨591, 607, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_36 :
    ltS31_boxOk 22 ⟨607, 623, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_37 :
    ltS31_boxOk 22 ⟨623, 639, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_38 :
    ltS31_boxOk 22 ⟨639, 655, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_39 :
    ltS31_boxOk 22 ⟨655, 671, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_40 :
    ltS31_boxOk 22 ⟨671, 687, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_41 :
    ltS31_boxOk 22 ⟨687, 703, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_42 :
    ltS31_boxOk 22 ⟨703, 719, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_43 :
    ltS31_boxOk 22 ⟨719, 751, 16, 14, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_44 :
    ltS31_boxOk 22 ⟨751, 783, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_45 :
    ltS31_boxOk 22 ⟨783, 815, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_46 :
    ltS31_boxOk 22 ⟨815, 847, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_47 :
    ltS31_boxOk 22 ⟨847, 879, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_48 :
    ltS31_boxOk 22 ⟨879, 911, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_49 :
    ltS31_boxOk 22 ⟨911, 943, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_50 :
    ltS31_boxOk 22 ⟨943, 975, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_51 :
    ltS31_boxOk 22 ⟨975, 1007, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_52 :
    ltS31_boxOk 22 ⟨1007, 1039, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_53 :
    ltS31_boxOk 22 ⟨1039, 1071, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_54 :
    ltS31_boxOk 22 ⟨1071, 1135, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp22_55 :
    ltS31_boxOk 22 ⟨1135, 1152, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS31_sp22_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      22 72 1 23 1 ltS31_sp22_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp22_55 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
