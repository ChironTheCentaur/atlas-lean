/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baCore

/-!
# Single-Correlator Spinning Continuum Chunk 7 for `[0.51805, 0.518225] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..24]` for `top_1ba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_1ba_sp18_0 :
    top_1ba_boxOk 18 ⟨304, 305, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_1 :
    top_1ba_boxOk 18 ⟨305, 306, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_2 :
    top_1ba_boxOk 18 ⟨306, 307, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_3 :
    top_1ba_boxOk 18 ⟨307, 309, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_4 :
    top_1ba_boxOk 18 ⟨309, 311, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_5 :
    top_1ba_boxOk 18 ⟨311, 313, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_6 :
    top_1ba_boxOk 18 ⟨313, 315, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_7 :
    top_1ba_boxOk 18 ⟨315, 317, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_8 :
    top_1ba_boxOk 18 ⟨317, 319, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_9 :
    top_1ba_boxOk 18 ⟨319, 321, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_10 :
    top_1ba_boxOk 18 ⟨321, 323, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_11 :
    top_1ba_boxOk 18 ⟨323, 325, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_12 :
    top_1ba_boxOk 18 ⟨325, 327, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_13 :
    top_1ba_boxOk 18 ⟨327, 329, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_14 :
    top_1ba_boxOk 18 ⟨329, 331, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_15 :
    top_1ba_boxOk 18 ⟨331, 333, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_16 :
    top_1ba_boxOk 18 ⟨333, 335, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_17 :
    top_1ba_boxOk 18 ⟨335, 337, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_18 :
    top_1ba_boxOk 18 ⟨337, 339, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_19 :
    top_1ba_boxOk 18 ⟨339, 341, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_20 :
    top_1ba_boxOk 18 ⟨341, 345, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_21 :
    top_1ba_boxOk 18 ⟨345, 349, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_22 :
    top_1ba_boxOk 18 ⟨349, 353, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_23 :
    top_1ba_boxOk 18 ⟨353, 357, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_24 :
    top_1ba_boxOk 18 ⟨357, 361, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_25 :
    top_1ba_boxOk 18 ⟨361, 365, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_26 :
    top_1ba_boxOk 18 ⟨365, 369, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_27 :
    top_1ba_boxOk 18 ⟨369, 373, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_28 :
    top_1ba_boxOk 18 ⟨373, 377, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_29 :
    top_1ba_boxOk 18 ⟨377, 381, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_30 :
    top_1ba_boxOk 18 ⟨381, 385, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_31 :
    top_1ba_boxOk 18 ⟨385, 389, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_32 :
    top_1ba_boxOk 18 ⟨389, 393, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_33 :
    top_1ba_boxOk 18 ⟨393, 397, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_34 :
    top_1ba_boxOk 18 ⟨397, 405, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_35 :
    top_1ba_boxOk 18 ⟨405, 413, 16, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_36 :
    top_1ba_boxOk 18 ⟨413, 421, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_37 :
    top_1ba_boxOk 18 ⟨421, 429, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_38 :
    top_1ba_boxOk 18 ⟨429, 437, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_39 :
    top_1ba_boxOk 18 ⟨437, 445, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_40 :
    top_1ba_boxOk 18 ⟨445, 453, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_41 :
    top_1ba_boxOk 18 ⟨453, 461, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_42 :
    top_1ba_boxOk 18 ⟨461, 469, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_43 :
    top_1ba_boxOk 18 ⟨469, 477, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_44 :
    top_1ba_boxOk 18 ⟨477, 485, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_45 :
    top_1ba_boxOk 18 ⟨485, 493, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_46 :
    top_1ba_boxOk 18 ⟨493, 509, 16, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_47 :
    top_1ba_boxOk 18 ⟨509, 525, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_48 :
    top_1ba_boxOk 18 ⟨525, 541, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_49 :
    top_1ba_boxOk 18 ⟨541, 557, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_50 :
    top_1ba_boxOk 18 ⟨557, 573, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_51 :
    top_1ba_boxOk 18 ⟨573, 589, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_52 :
    top_1ba_boxOk 18 ⟨589, 605, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_53 :
    top_1ba_boxOk 18 ⟨605, 621, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_54 :
    top_1ba_boxOk 18 ⟨621, 637, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_55 :
    top_1ba_boxOk 18 ⟨637, 653, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_56 :
    top_1ba_boxOk 18 ⟨653, 669, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_57 :
    top_1ba_boxOk 18 ⟨669, 701, 16, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_58 :
    top_1ba_boxOk 18 ⟨701, 733, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_59 :
    top_1ba_boxOk 18 ⟨733, 765, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_60 :
    top_1ba_boxOk 18 ⟨765, 797, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_61 :
    top_1ba_boxOk 18 ⟨797, 829, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_62 :
    top_1ba_boxOk 18 ⟨829, 861, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_63 :
    top_1ba_boxOk 18 ⟨861, 893, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_64 :
    top_1ba_boxOk 18 ⟨893, 925, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp18_65 :
    top_1ba_boxOk 18 ⟨925, 960, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      18 60 1 19 1 top_1ba_sp18_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp18_65 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp20_0 :
    top_1ba_boxOk 20 ⟨168, 169, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_1 :
    top_1ba_boxOk 20 ⟨169, 170, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_2 :
    top_1ba_boxOk 20 ⟨170, 171, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_3 :
    top_1ba_boxOk 20 ⟨171, 172, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_4 :
    top_1ba_boxOk 20 ⟨172, 173, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_5 :
    top_1ba_boxOk 20 ⟨173, 174, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_6 :
    top_1ba_boxOk 20 ⟨174, 175, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_7 :
    top_1ba_boxOk 20 ⟨175, 176, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_8 :
    top_1ba_boxOk 20 ⟨176, 177, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_9 :
    top_1ba_boxOk 20 ⟨177, 178, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_10 :
    top_1ba_boxOk 20 ⟨178, 179, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_11 :
    top_1ba_boxOk 20 ⟨179, 180, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_12 :
    top_1ba_boxOk 20 ⟨180, 181, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_13 :
    top_1ba_boxOk 20 ⟨181, 183, 8, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_14 :
    top_1ba_boxOk 20 ⟨183, 185, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_15 :
    top_1ba_boxOk 20 ⟨185, 187, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_16 :
    top_1ba_boxOk 20 ⟨187, 189, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_17 :
    top_1ba_boxOk 20 ⟨189, 191, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_18 :
    top_1ba_boxOk 20 ⟨191, 193, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_19 :
    top_1ba_boxOk 20 ⟨193, 195, 8, 18, 5, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_20 :
    top_1ba_boxOk 20 ⟨195, 197, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_21 :
    top_1ba_boxOk 20 ⟨197, 199, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_22 :
    top_1ba_boxOk 20 ⟨199, 201, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_23 :
    top_1ba_boxOk 20 ⟨201, 203, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_24 :
    top_1ba_boxOk 20 ⟨203, 205, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_25 :
    top_1ba_boxOk 20 ⟨205, 207, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_26 :
    top_1ba_boxOk 20 ⟨207, 209, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_27 :
    top_1ba_boxOk 20 ⟨209, 211, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_28 :
    top_1ba_boxOk 20 ⟨211, 215, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_29 :
    top_1ba_boxOk 20 ⟨215, 219, 8, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_30 :
    top_1ba_boxOk 20 ⟨219, 223, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_31 :
    top_1ba_boxOk 20 ⟨223, 227, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_32 :
    top_1ba_boxOk 20 ⟨227, 231, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_33 :
    top_1ba_boxOk 20 ⟨231, 235, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_34 :
    top_1ba_boxOk 20 ⟨235, 239, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_35 :
    top_1ba_boxOk 20 ⟨239, 243, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_36 :
    top_1ba_boxOk 20 ⟨243, 247, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_37 :
    top_1ba_boxOk 20 ⟨247, 251, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_38 :
    top_1ba_boxOk 20 ⟨251, 255, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_39 :
    top_1ba_boxOk 20 ⟨255, 259, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_40 :
    top_1ba_boxOk 20 ⟨259, 267, 8, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_41 :
    top_1ba_boxOk 20 ⟨267, 275, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_42 :
    top_1ba_boxOk 20 ⟨275, 283, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_43 :
    top_1ba_boxOk 20 ⟨283, 291, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_44 :
    top_1ba_boxOk 20 ⟨291, 299, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_45 :
    top_1ba_boxOk 20 ⟨299, 307, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_46 :
    top_1ba_boxOk 20 ⟨307, 315, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_47 :
    top_1ba_boxOk 20 ⟨315, 323, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_48 :
    top_1ba_boxOk 20 ⟨323, 331, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_49 :
    top_1ba_boxOk 20 ⟨331, 339, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_50 :
    top_1ba_boxOk 20 ⟨339, 347, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_51 :
    top_1ba_boxOk 20 ⟨347, 363, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_52 :
    top_1ba_boxOk 20 ⟨363, 379, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_53 :
    top_1ba_boxOk 20 ⟨379, 395, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_54 :
    top_1ba_boxOk 20 ⟨395, 411, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_55 :
    top_1ba_boxOk 20 ⟨411, 427, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_56 :
    top_1ba_boxOk 20 ⟨427, 443, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_57 :
    top_1ba_boxOk 20 ⟨443, 459, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp20_58 :
    top_1ba_boxOk 20 ⟨459, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp20_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      20 60 1 21 1 top_1ba_sp20_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp20_58 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp22_0 :
    top_1ba_boxOk 22 ⟨184, 185, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_1 :
    top_1ba_boxOk 22 ⟨185, 186, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_2 :
    top_1ba_boxOk 22 ⟨186, 187, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_3 :
    top_1ba_boxOk 22 ⟨187, 188, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_4 :
    top_1ba_boxOk 22 ⟨188, 189, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_5 :
    top_1ba_boxOk 22 ⟨189, 190, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_6 :
    top_1ba_boxOk 22 ⟨190, 191, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_7 :
    top_1ba_boxOk 22 ⟨191, 192, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_8 :
    top_1ba_boxOk 22 ⟨96, 97, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_9 :
    top_1ba_boxOk 22 ⟨97, 98, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_10 :
    top_1ba_boxOk 22 ⟨98, 99, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_11 :
    top_1ba_boxOk 22 ⟨99, 100, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_12 :
    top_1ba_boxOk 22 ⟨100, 101, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_13 :
    top_1ba_boxOk 22 ⟨101, 102, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_14 :
    top_1ba_boxOk 22 ⟨102, 103, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_15 :
    top_1ba_boxOk 22 ⟨103, 104, 4, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_16 :
    top_1ba_boxOk 22 ⟨104, 105, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_17 :
    top_1ba_boxOk 22 ⟨105, 106, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_18 :
    top_1ba_boxOk 22 ⟨106, 107, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_19 :
    top_1ba_boxOk 22 ⟨107, 108, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_20 :
    top_1ba_boxOk 22 ⟨108, 109, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_21 :
    top_1ba_boxOk 22 ⟨109, 110, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_22 :
    top_1ba_boxOk 22 ⟨110, 111, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_23 :
    top_1ba_boxOk 22 ⟨111, 113, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_24 :
    top_1ba_boxOk 22 ⟨113, 115, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_25 :
    top_1ba_boxOk 22 ⟨115, 117, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_26 :
    top_1ba_boxOk 22 ⟨117, 119, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_27 :
    top_1ba_boxOk 22 ⟨119, 121, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_28 :
    top_1ba_boxOk 22 ⟨121, 123, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_29 :
    top_1ba_boxOk 22 ⟨123, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_30 :
    top_1ba_boxOk 22 ⟨125, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_31 :
    top_1ba_boxOk 22 ⟨127, 129, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_32 :
    top_1ba_boxOk 22 ⟨129, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_33 :
    top_1ba_boxOk 22 ⟨131, 133, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_34 :
    top_1ba_boxOk 22 ⟨133, 135, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_35 :
    top_1ba_boxOk 22 ⟨135, 139, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_36 :
    top_1ba_boxOk 22 ⟨139, 143, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_37 :
    top_1ba_boxOk 22 ⟨143, 147, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_38 :
    top_1ba_boxOk 22 ⟨147, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_39 :
    top_1ba_boxOk 22 ⟨151, 155, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_40 :
    top_1ba_boxOk 22 ⟨155, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_41 :
    top_1ba_boxOk 22 ⟨159, 163, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_42 :
    top_1ba_boxOk 22 ⟨163, 167, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_43 :
    top_1ba_boxOk 22 ⟨167, 171, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_44 :
    top_1ba_boxOk 22 ⟨171, 175, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_45 :
    top_1ba_boxOk 22 ⟨175, 179, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_46 :
    top_1ba_boxOk 22 ⟨179, 187, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_47 :
    top_1ba_boxOk 22 ⟨187, 195, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_48 :
    top_1ba_boxOk 22 ⟨195, 203, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_49 :
    top_1ba_boxOk 22 ⟨203, 211, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_50 :
    top_1ba_boxOk 22 ⟨211, 219, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_51 :
    top_1ba_boxOk 22 ⟨219, 227, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_52 :
    top_1ba_boxOk 22 ⟨454, 467, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp22_53 :
    top_1ba_boxOk 22 ⟨467, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp22_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      22 60 1 23 1 top_1ba_sp22_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp22_53 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp24_0 :
    top_1ba_boxOk 24 ⟨200, 201, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_1 :
    top_1ba_boxOk 24 ⟨201, 202, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_2 :
    top_1ba_boxOk 24 ⟨202, 203, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_3 :
    top_1ba_boxOk 24 ⟨203, 204, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_4 :
    top_1ba_boxOk 24 ⟨102, 103, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_5 :
    top_1ba_boxOk 24 ⟨103, 104, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_6 :
    top_1ba_boxOk 24 ⟨104, 105, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_7 :
    top_1ba_boxOk 24 ⟨105, 106, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_8 :
    top_1ba_boxOk 24 ⟨106, 107, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_9 :
    top_1ba_boxOk 24 ⟨107, 108, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_10 :
    top_1ba_boxOk 24 ⟨108, 109, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_11 :
    top_1ba_boxOk 24 ⟨109, 110, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_12 :
    top_1ba_boxOk 24 ⟨110, 111, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_13 :
    top_1ba_boxOk 24 ⟨111, 112, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_14 :
    top_1ba_boxOk 24 ⟨112, 113, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_15 :
    top_1ba_boxOk 24 ⟨113, 114, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_16 :
    top_1ba_boxOk 24 ⟨114, 115, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_17 :
    top_1ba_boxOk 24 ⟨115, 116, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_18 :
    top_1ba_boxOk 24 ⟨116, 117, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_19 :
    top_1ba_boxOk 24 ⟨117, 119, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_20 :
    top_1ba_boxOk 24 ⟨119, 121, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_21 :
    top_1ba_boxOk 24 ⟨121, 123, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_22 :
    top_1ba_boxOk 24 ⟨123, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_23 :
    top_1ba_boxOk 24 ⟨125, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_24 :
    top_1ba_boxOk 24 ⟨127, 129, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_25 :
    top_1ba_boxOk 24 ⟨129, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_26 :
    top_1ba_boxOk 24 ⟨131, 133, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_27 :
    top_1ba_boxOk 24 ⟨133, 135, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_28 :
    top_1ba_boxOk 24 ⟨135, 137, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_29 :
    top_1ba_boxOk 24 ⟨137, 139, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_30 :
    top_1ba_boxOk 24 ⟨139, 141, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_31 :
    top_1ba_boxOk 24 ⟨141, 145, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_32 :
    top_1ba_boxOk 24 ⟨145, 149, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_33 :
    top_1ba_boxOk 24 ⟨149, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_34 :
    top_1ba_boxOk 24 ⟨153, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_35 :
    top_1ba_boxOk 24 ⟨157, 161, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_36 :
    top_1ba_boxOk 24 ⟨161, 165, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_37 :
    top_1ba_boxOk 24 ⟨165, 169, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_38 :
    top_1ba_boxOk 24 ⟨169, 173, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_39 :
    top_1ba_boxOk 24 ⟨173, 177, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_40 :
    top_1ba_boxOk 24 ⟨177, 181, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_41 :
    top_1ba_boxOk 24 ⟨181, 185, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_42 :
    top_1ba_boxOk 24 ⟨185, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_43 :
    top_1ba_boxOk 24 ⟨193, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_44 :
    top_1ba_boxOk 24 ⟨201, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_45 :
    top_1ba_boxOk 24 ⟨209, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_46 :
    top_1ba_boxOk 24 ⟨217, 225, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_47 :
    top_1ba_boxOk 24 ⟨450, 465, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp24_48 :
    top_1ba_boxOk 24 ⟨465, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp24_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      24 60 1 25 1 top_1ba_sp24_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp24_48 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
