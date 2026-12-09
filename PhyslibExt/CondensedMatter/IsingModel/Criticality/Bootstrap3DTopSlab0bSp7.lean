/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bCore

/-!
# Single Spin Chunk 7 for `[0.51735, 0.51770] x [1.4250, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..18]` for `top_0b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_0b_sp16_0 :
    top_0b_boxOk 16 ⟨272, 273, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_1 :
    top_0b_boxOk 16 ⟨273, 274, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_2 :
    top_0b_boxOk 16 ⟨274, 275, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_3 :
    top_0b_boxOk 16 ⟨275, 276, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_4 :
    top_0b_boxOk 16 ⟨276, 277, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_5 :
    top_0b_boxOk 16 ⟨277, 278, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_6 :
    top_0b_boxOk 16 ⟨278, 279, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_7 :
    top_0b_boxOk 16 ⟨279, 280, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_8 :
    top_0b_boxOk 16 ⟨280, 281, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_9 :
    top_0b_boxOk 16 ⟨281, 282, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_10 :
    top_0b_boxOk 16 ⟨282, 283, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_11 :
    top_0b_boxOk 16 ⟨283, 284, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_12 :
    top_0b_boxOk 16 ⟨284, 285, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_13 :
    top_0b_boxOk 16 ⟨285, 287, 16, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_14 :
    top_0b_boxOk 16 ⟨287, 289, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_15 :
    top_0b_boxOk 16 ⟨289, 291, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_16 :
    top_0b_boxOk 16 ⟨291, 293, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_17 :
    top_0b_boxOk 16 ⟨293, 295, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_18 :
    top_0b_boxOk 16 ⟨295, 297, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_19 :
    top_0b_boxOk 16 ⟨297, 299, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_20 :
    top_0b_boxOk 16 ⟨299, 301, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_21 :
    top_0b_boxOk 16 ⟨301, 303, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_22 :
    top_0b_boxOk 16 ⟨303, 305, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_23 :
    top_0b_boxOk 16 ⟨305, 307, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_24 :
    top_0b_boxOk 16 ⟨307, 309, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_25 :
    top_0b_boxOk 16 ⟨309, 311, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_26 :
    top_0b_boxOk 16 ⟨311, 313, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_27 :
    top_0b_boxOk 16 ⟨313, 315, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_28 :
    top_0b_boxOk 16 ⟨315, 317, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_29 :
    top_0b_boxOk 16 ⟨317, 319, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_30 :
    top_0b_boxOk 16 ⟨319, 321, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_31 :
    top_0b_boxOk 16 ⟨321, 325, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_32 :
    top_0b_boxOk 16 ⟨325, 329, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_33 :
    top_0b_boxOk 16 ⟨329, 333, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_34 :
    top_0b_boxOk 16 ⟨333, 337, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_35 :
    top_0b_boxOk 16 ⟨337, 341, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_36 :
    top_0b_boxOk 16 ⟨341, 345, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_37 :
    top_0b_boxOk 16 ⟨345, 349, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_38 :
    top_0b_boxOk 16 ⟨349, 353, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_39 :
    top_0b_boxOk 16 ⟨353, 357, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_40 :
    top_0b_boxOk 16 ⟨357, 361, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_41 :
    top_0b_boxOk 16 ⟨361, 365, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_42 :
    top_0b_boxOk 16 ⟨365, 369, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_43 :
    top_0b_boxOk 16 ⟨369, 373, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_44 :
    top_0b_boxOk 16 ⟨373, 381, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_45 :
    top_0b_boxOk 16 ⟨381, 389, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_46 :
    top_0b_boxOk 16 ⟨389, 397, 16, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_47 :
    top_0b_boxOk 16 ⟨397, 405, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_48 :
    top_0b_boxOk 16 ⟨405, 413, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_49 :
    top_0b_boxOk 16 ⟨413, 421, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_50 :
    top_0b_boxOk 16 ⟨421, 429, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_51 :
    top_0b_boxOk 16 ⟨429, 437, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_52 :
    top_0b_boxOk 16 ⟨437, 445, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_53 :
    top_0b_boxOk 16 ⟨445, 453, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_54 :
    top_0b_boxOk 16 ⟨453, 461, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_55 :
    top_0b_boxOk 16 ⟨461, 469, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_56 :
    top_0b_boxOk 16 ⟨469, 485, 16, 16, 5, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_57 :
    top_0b_boxOk 16 ⟨485, 501, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_58 :
    top_0b_boxOk 16 ⟨501, 517, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_59 :
    top_0b_boxOk 16 ⟨517, 533, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_60 :
    top_0b_boxOk 16 ⟨533, 549, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_61 :
    top_0b_boxOk 16 ⟨549, 565, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_62 :
    top_0b_boxOk 16 ⟨565, 581, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_63 :
    top_0b_boxOk 16 ⟨581, 597, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_64 :
    top_0b_boxOk 16 ⟨597, 613, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_65 :
    top_0b_boxOk 16 ⟨613, 629, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_66 :
    top_0b_boxOk 16 ⟨629, 645, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_67 :
    top_0b_boxOk 16 ⟨645, 677, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_68 :
    top_0b_boxOk 16 ⟨677, 709, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_69 :
    top_0b_boxOk 16 ⟨709, 741, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_70 :
    top_0b_boxOk 16 ⟨741, 773, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_71 :
    top_0b_boxOk 16 ⟨773, 805, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_72 :
    top_0b_boxOk 16 ⟨805, 837, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_73 :
    top_0b_boxOk 16 ⟨837, 869, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_74 :
    top_0b_boxOk 16 ⟨869, 901, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_75 :
    top_0b_boxOk 16 ⟨1802, 1861, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp16_76 :
    top_0b_boxOk 16 ⟨1861, 1920, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_0b_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      16 60 1 17 1 top_0b_sp16_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp16_76 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_0b_sp18_0 :
    top_0b_boxOk 18 ⟨304, 305, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_1 :
    top_0b_boxOk 18 ⟨305, 306, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_2 :
    top_0b_boxOk 18 ⟨306, 307, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_3 :
    top_0b_boxOk 18 ⟨307, 309, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_4 :
    top_0b_boxOk 18 ⟨309, 311, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_5 :
    top_0b_boxOk 18 ⟨311, 313, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_6 :
    top_0b_boxOk 18 ⟨313, 315, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_7 :
    top_0b_boxOk 18 ⟨315, 317, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_8 :
    top_0b_boxOk 18 ⟨317, 319, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_9 :
    top_0b_boxOk 18 ⟨319, 321, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_10 :
    top_0b_boxOk 18 ⟨321, 323, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_11 :
    top_0b_boxOk 18 ⟨323, 325, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_12 :
    top_0b_boxOk 18 ⟨325, 327, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_13 :
    top_0b_boxOk 18 ⟨327, 329, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_14 :
    top_0b_boxOk 18 ⟨329, 331, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_15 :
    top_0b_boxOk 18 ⟨331, 333, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_16 :
    top_0b_boxOk 18 ⟨333, 335, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_17 :
    top_0b_boxOk 18 ⟨335, 337, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_18 :
    top_0b_boxOk 18 ⟨337, 339, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_19 :
    top_0b_boxOk 18 ⟨339, 341, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_20 :
    top_0b_boxOk 18 ⟨341, 345, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_21 :
    top_0b_boxOk 18 ⟨345, 349, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_22 :
    top_0b_boxOk 18 ⟨349, 353, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_23 :
    top_0b_boxOk 18 ⟨353, 357, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_24 :
    top_0b_boxOk 18 ⟨357, 361, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_25 :
    top_0b_boxOk 18 ⟨361, 365, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_26 :
    top_0b_boxOk 18 ⟨365, 369, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_27 :
    top_0b_boxOk 18 ⟨369, 373, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_28 :
    top_0b_boxOk 18 ⟨373, 377, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_29 :
    top_0b_boxOk 18 ⟨377, 381, 16, 19, 5, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_30 :
    top_0b_boxOk 18 ⟨381, 385, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_31 :
    top_0b_boxOk 18 ⟨385, 389, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_32 :
    top_0b_boxOk 18 ⟨389, 393, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_33 :
    top_0b_boxOk 18 ⟨393, 397, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_34 :
    top_0b_boxOk 18 ⟨397, 405, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_35 :
    top_0b_boxOk 18 ⟨405, 413, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_36 :
    top_0b_boxOk 18 ⟨413, 421, 16, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_37 :
    top_0b_boxOk 18 ⟨421, 429, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_38 :
    top_0b_boxOk 18 ⟨429, 437, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_39 :
    top_0b_boxOk 18 ⟨437, 445, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_40 :
    top_0b_boxOk 18 ⟨445, 453, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_41 :
    top_0b_boxOk 18 ⟨453, 461, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_42 :
    top_0b_boxOk 18 ⟨461, 469, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_43 :
    top_0b_boxOk 18 ⟨469, 477, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_44 :
    top_0b_boxOk 18 ⟨477, 485, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_45 :
    top_0b_boxOk 18 ⟨485, 493, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_46 :
    top_0b_boxOk 18 ⟨493, 509, 16, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_47 :
    top_0b_boxOk 18 ⟨509, 525, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_48 :
    top_0b_boxOk 18 ⟨525, 541, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_49 :
    top_0b_boxOk 18 ⟨541, 557, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_50 :
    top_0b_boxOk 18 ⟨557, 573, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_51 :
    top_0b_boxOk 18 ⟨573, 589, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_52 :
    top_0b_boxOk 18 ⟨589, 605, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_53 :
    top_0b_boxOk 18 ⟨605, 621, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_54 :
    top_0b_boxOk 18 ⟨621, 637, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_55 :
    top_0b_boxOk 18 ⟨637, 653, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_56 :
    top_0b_boxOk 18 ⟨653, 669, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_57 :
    top_0b_boxOk 18 ⟨669, 701, 16, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_58 :
    top_0b_boxOk 18 ⟨701, 733, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_59 :
    top_0b_boxOk 18 ⟨733, 765, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_60 :
    top_0b_boxOk 18 ⟨765, 797, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_61 :
    top_0b_boxOk 18 ⟨797, 829, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_62 :
    top_0b_boxOk 18 ⟨829, 861, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_63 :
    top_0b_boxOk 18 ⟨861, 893, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_64 :
    top_0b_boxOk 18 ⟨893, 925, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp18_65 :
    top_0b_boxOk 18 ⟨925, 960, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem top_0b_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      18 60 1 19 1 top_0b_sp18_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp18_65 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
