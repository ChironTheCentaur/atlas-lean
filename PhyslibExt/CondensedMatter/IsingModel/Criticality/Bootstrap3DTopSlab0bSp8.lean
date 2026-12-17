/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bCore

/-!
# Single Spin Chunk 8 for `[0.51735, 0.51770] x [1.4250, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..26]` for `top_0b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_0b_sp20_0 :
    top_0b_boxOk 20 ⟨168, 169, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_1 :
    top_0b_boxOk 20 ⟨169, 170, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_2 :
    top_0b_boxOk 20 ⟨170, 171, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_3 :
    top_0b_boxOk 20 ⟨171, 172, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_4 :
    top_0b_boxOk 20 ⟨172, 173, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_5 :
    top_0b_boxOk 20 ⟨173, 174, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_6 :
    top_0b_boxOk 20 ⟨174, 175, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_7 :
    top_0b_boxOk 20 ⟨175, 176, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_8 :
    top_0b_boxOk 20 ⟨176, 177, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_9 :
    top_0b_boxOk 20 ⟨177, 178, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_10 :
    top_0b_boxOk 20 ⟨178, 179, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_11 :
    top_0b_boxOk 20 ⟨179, 180, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_12 :
    top_0b_boxOk 20 ⟨180, 181, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_13 :
    top_0b_boxOk 20 ⟨181, 183, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_14 :
    top_0b_boxOk 20 ⟨183, 185, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_15 :
    top_0b_boxOk 20 ⟨185, 187, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_16 :
    top_0b_boxOk 20 ⟨187, 189, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_17 :
    top_0b_boxOk 20 ⟨189, 191, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_18 :
    top_0b_boxOk 20 ⟨191, 193, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_19 :
    top_0b_boxOk 20 ⟨193, 195, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_20 :
    top_0b_boxOk 20 ⟨195, 197, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_21 :
    top_0b_boxOk 20 ⟨197, 199, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_22 :
    top_0b_boxOk 20 ⟨199, 201, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_23 :
    top_0b_boxOk 20 ⟨201, 203, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_24 :
    top_0b_boxOk 20 ⟨203, 205, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_25 :
    top_0b_boxOk 20 ⟨205, 207, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_26 :
    top_0b_boxOk 20 ⟨207, 209, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_27 :
    top_0b_boxOk 20 ⟨209, 211, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_28 :
    top_0b_boxOk 20 ⟨211, 215, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_29 :
    top_0b_boxOk 20 ⟨215, 219, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_30 :
    top_0b_boxOk 20 ⟨219, 223, 8, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_31 :
    top_0b_boxOk 20 ⟨223, 227, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_32 :
    top_0b_boxOk 20 ⟨227, 231, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_33 :
    top_0b_boxOk 20 ⟨231, 235, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_34 :
    top_0b_boxOk 20 ⟨235, 239, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_35 :
    top_0b_boxOk 20 ⟨239, 243, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_36 :
    top_0b_boxOk 20 ⟨243, 247, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_37 :
    top_0b_boxOk 20 ⟨247, 251, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_38 :
    top_0b_boxOk 20 ⟨251, 255, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_39 :
    top_0b_boxOk 20 ⟨255, 259, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_40 :
    top_0b_boxOk 20 ⟨259, 267, 8, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_41 :
    top_0b_boxOk 20 ⟨267, 275, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_42 :
    top_0b_boxOk 20 ⟨275, 283, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_43 :
    top_0b_boxOk 20 ⟨283, 291, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_44 :
    top_0b_boxOk 20 ⟨291, 299, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_45 :
    top_0b_boxOk 20 ⟨299, 307, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_46 :
    top_0b_boxOk 20 ⟨307, 315, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_47 :
    top_0b_boxOk 20 ⟨315, 323, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_48 :
    top_0b_boxOk 20 ⟨323, 331, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_49 :
    top_0b_boxOk 20 ⟨331, 339, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_50 :
    top_0b_boxOk 20 ⟨339, 347, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_51 :
    top_0b_boxOk 20 ⟨347, 363, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_52 :
    top_0b_boxOk 20 ⟨363, 379, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_53 :
    top_0b_boxOk 20 ⟨379, 395, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_54 :
    top_0b_boxOk 20 ⟨395, 411, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_55 :
    top_0b_boxOk 20 ⟨411, 427, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_56 :
    top_0b_boxOk 20 ⟨427, 443, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_57 :
    top_0b_boxOk 20 ⟨443, 459, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp20_58 :
    top_0b_boxOk 20 ⟨459, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem top_0b_sp20_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      20 60 1 21 1 top_0b_sp20_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp20_58 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_0b_sp22_0 :
    top_0b_boxOk 22 ⟨184, 185, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_1 :
    top_0b_boxOk 22 ⟨185, 186, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_2 :
    top_0b_boxOk 22 ⟨186, 187, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_3 :
    top_0b_boxOk 22 ⟨187, 188, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_4 :
    top_0b_boxOk 22 ⟨188, 189, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_5 :
    top_0b_boxOk 22 ⟨189, 190, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_6 :
    top_0b_boxOk 22 ⟨190, 191, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_7 :
    top_0b_boxOk 22 ⟨191, 192, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_8 :
    top_0b_boxOk 22 ⟨96, 97, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_9 :
    top_0b_boxOk 22 ⟨97, 98, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_10 :
    top_0b_boxOk 22 ⟨98, 99, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_11 :
    top_0b_boxOk 22 ⟨99, 100, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_12 :
    top_0b_boxOk 22 ⟨100, 101, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_13 :
    top_0b_boxOk 22 ⟨101, 102, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_14 :
    top_0b_boxOk 22 ⟨102, 103, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_15 :
    top_0b_boxOk 22 ⟨103, 104, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_16 :
    top_0b_boxOk 22 ⟨104, 105, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_17 :
    top_0b_boxOk 22 ⟨105, 106, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_18 :
    top_0b_boxOk 22 ⟨106, 107, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_19 :
    top_0b_boxOk 22 ⟨107, 108, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_20 :
    top_0b_boxOk 22 ⟨108, 109, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_21 :
    top_0b_boxOk 22 ⟨109, 110, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_22 :
    top_0b_boxOk 22 ⟨110, 111, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_23 :
    top_0b_boxOk 22 ⟨111, 113, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_24 :
    top_0b_boxOk 22 ⟨113, 115, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_25 :
    top_0b_boxOk 22 ⟨115, 117, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_26 :
    top_0b_boxOk 22 ⟨117, 119, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_27 :
    top_0b_boxOk 22 ⟨119, 121, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_28 :
    top_0b_boxOk 22 ⟨121, 123, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_29 :
    top_0b_boxOk 22 ⟨123, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_30 :
    top_0b_boxOk 22 ⟨125, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_31 :
    top_0b_boxOk 22 ⟨127, 129, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_32 :
    top_0b_boxOk 22 ⟨129, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_33 :
    top_0b_boxOk 22 ⟨131, 133, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_34 :
    top_0b_boxOk 22 ⟨133, 135, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_35 :
    top_0b_boxOk 22 ⟨135, 139, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_36 :
    top_0b_boxOk 22 ⟨139, 143, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_37 :
    top_0b_boxOk 22 ⟨143, 147, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_38 :
    top_0b_boxOk 22 ⟨147, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_39 :
    top_0b_boxOk 22 ⟨151, 155, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_40 :
    top_0b_boxOk 22 ⟨155, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_41 :
    top_0b_boxOk 22 ⟨159, 163, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_42 :
    top_0b_boxOk 22 ⟨163, 167, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_43 :
    top_0b_boxOk 22 ⟨167, 171, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_44 :
    top_0b_boxOk 22 ⟨171, 175, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_45 :
    top_0b_boxOk 22 ⟨175, 179, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_46 :
    top_0b_boxOk 22 ⟨179, 187, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_47 :
    top_0b_boxOk 22 ⟨187, 195, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_48 :
    top_0b_boxOk 22 ⟨195, 203, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_49 :
    top_0b_boxOk 22 ⟨203, 211, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_50 :
    top_0b_boxOk 22 ⟨211, 219, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_51 :
    top_0b_boxOk 22 ⟨219, 227, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_52 :
    top_0b_boxOk 22 ⟨454, 467, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp22_53 :
    top_0b_boxOk 22 ⟨467, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_0b_sp22_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      22 60 1 23 1 top_0b_sp22_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp22_53 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_0b_sp24_0 :
    top_0b_boxOk 24 ⟨200, 201, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_1 :
    top_0b_boxOk 24 ⟨201, 202, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_2 :
    top_0b_boxOk 24 ⟨202, 203, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_3 :
    top_0b_boxOk 24 ⟨203, 204, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_4 :
    top_0b_boxOk 24 ⟨102, 103, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_5 :
    top_0b_boxOk 24 ⟨103, 104, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_6 :
    top_0b_boxOk 24 ⟨104, 105, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_7 :
    top_0b_boxOk 24 ⟨105, 106, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_8 :
    top_0b_boxOk 24 ⟨106, 107, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_9 :
    top_0b_boxOk 24 ⟨107, 108, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_10 :
    top_0b_boxOk 24 ⟨108, 109, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_11 :
    top_0b_boxOk 24 ⟨109, 110, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_12 :
    top_0b_boxOk 24 ⟨110, 111, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_13 :
    top_0b_boxOk 24 ⟨111, 112, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_14 :
    top_0b_boxOk 24 ⟨112, 113, 4, 16, 5, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_15 :
    top_0b_boxOk 24 ⟨113, 114, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_16 :
    top_0b_boxOk 24 ⟨114, 115, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_17 :
    top_0b_boxOk 24 ⟨115, 116, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_18 :
    top_0b_boxOk 24 ⟨116, 117, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_19 :
    top_0b_boxOk 24 ⟨117, 119, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_20 :
    top_0b_boxOk 24 ⟨119, 121, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_21 :
    top_0b_boxOk 24 ⟨121, 123, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_22 :
    top_0b_boxOk 24 ⟨123, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_23 :
    top_0b_boxOk 24 ⟨125, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_24 :
    top_0b_boxOk 24 ⟨127, 129, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_25 :
    top_0b_boxOk 24 ⟨129, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_26 :
    top_0b_boxOk 24 ⟨131, 133, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_27 :
    top_0b_boxOk 24 ⟨133, 135, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_28 :
    top_0b_boxOk 24 ⟨135, 137, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_29 :
    top_0b_boxOk 24 ⟨137, 139, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_30 :
    top_0b_boxOk 24 ⟨139, 141, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_31 :
    top_0b_boxOk 24 ⟨141, 145, 4, 13, 5, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_32 :
    top_0b_boxOk 24 ⟨145, 149, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_33 :
    top_0b_boxOk 24 ⟨149, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_34 :
    top_0b_boxOk 24 ⟨153, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_35 :
    top_0b_boxOk 24 ⟨157, 161, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_36 :
    top_0b_boxOk 24 ⟨161, 165, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_37 :
    top_0b_boxOk 24 ⟨165, 169, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_38 :
    top_0b_boxOk 24 ⟨169, 173, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_39 :
    top_0b_boxOk 24 ⟨173, 177, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_40 :
    top_0b_boxOk 24 ⟨177, 181, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_41 :
    top_0b_boxOk 24 ⟨181, 185, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_42 :
    top_0b_boxOk 24 ⟨185, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_43 :
    top_0b_boxOk 24 ⟨193, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_44 :
    top_0b_boxOk 24 ⟨201, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_45 :
    top_0b_boxOk 24 ⟨209, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_46 :
    top_0b_boxOk 24 ⟨217, 225, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_47 :
    top_0b_boxOk 24 ⟨450, 465, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp24_48 :
    top_0b_boxOk 24 ⟨465, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_0b_sp24_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      24 60 1 25 1 top_0b_sp24_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp24_48 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_0b_sp26_0 :
    top_0b_boxOk 26 ⟨216, 217, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_1 :
    top_0b_boxOk 26 ⟨217, 219, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_2 :
    top_0b_boxOk 26 ⟨219, 221, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_3 :
    top_0b_boxOk 26 ⟨221, 223, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_4 :
    top_0b_boxOk 26 ⟨223, 225, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_5 :
    top_0b_boxOk 26 ⟨225, 227, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_6 :
    top_0b_boxOk 26 ⟨227, 229, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_7 :
    top_0b_boxOk 26 ⟨229, 231, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_8 :
    top_0b_boxOk 26 ⟨231, 233, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_9 :
    top_0b_boxOk 26 ⟨233, 235, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_10 :
    top_0b_boxOk 26 ⟨235, 237, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_11 :
    top_0b_boxOk 26 ⟨237, 239, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_12 :
    top_0b_boxOk 26 ⟨239, 241, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_13 :
    top_0b_boxOk 26 ⟨241, 243, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_14 :
    top_0b_boxOk 26 ⟨243, 245, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_15 :
    top_0b_boxOk 26 ⟨245, 249, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_16 :
    top_0b_boxOk 26 ⟨249, 253, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_17 :
    top_0b_boxOk 26 ⟨253, 257, 8, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_18 :
    top_0b_boxOk 26 ⟨257, 261, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_19 :
    top_0b_boxOk 26 ⟨261, 265, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_20 :
    top_0b_boxOk 26 ⟨265, 269, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_21 :
    top_0b_boxOk 26 ⟨269, 273, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_22 :
    top_0b_boxOk 26 ⟨273, 277, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_23 :
    top_0b_boxOk 26 ⟨277, 281, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_24 :
    top_0b_boxOk 26 ⟨281, 285, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_25 :
    top_0b_boxOk 26 ⟨285, 289, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_26 :
    top_0b_boxOk 26 ⟨289, 293, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_27 :
    top_0b_boxOk 26 ⟨293, 301, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_28 :
    top_0b_boxOk 26 ⟨301, 309, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_29 :
    top_0b_boxOk 26 ⟨309, 317, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_30 :
    top_0b_boxOk 26 ⟨317, 325, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_31 :
    top_0b_boxOk 26 ⟨325, 333, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_32 :
    top_0b_boxOk 26 ⟨333, 341, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_33 :
    top_0b_boxOk 26 ⟨341, 349, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_34 :
    top_0b_boxOk 26 ⟨349, 357, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_35 :
    top_0b_boxOk 26 ⟨357, 365, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_36 :
    top_0b_boxOk 26 ⟨365, 373, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_37 :
    top_0b_boxOk 26 ⟨373, 381, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_38 :
    top_0b_boxOk 26 ⟨381, 397, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_39 :
    top_0b_boxOk 26 ⟨397, 413, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_40 :
    top_0b_boxOk 26 ⟨413, 429, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_41 :
    top_0b_boxOk 26 ⟨429, 445, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_42 :
    top_0b_boxOk 26 ⟨445, 461, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp26_43 :
    top_0b_boxOk 26 ⟨461, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem top_0b_sp26_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      26 60 1 27 1 top_0b_sp26_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp26_43 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
