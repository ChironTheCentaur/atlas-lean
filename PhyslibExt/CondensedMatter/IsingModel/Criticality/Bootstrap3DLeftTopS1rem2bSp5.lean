/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2bCore

/-!
# Single Spin Chunk 5 for `[0.5028125, 0.5030] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..16]` for `ltS1rem2b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem2b_sp12_0 :
    ltS1rem2b_boxOk 12 ⟨3328, 3329, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_1 :
    ltS1rem2b_boxOk 12 ⟨3329, 3331, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_2 :
    ltS1rem2b_boxOk 12 ⟨3331, 3335, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_3 :
    ltS1rem2b_boxOk 12 ⟨3335, 3343, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_4 :
    ltS1rem2b_boxOk 12 ⟨3343, 3351, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_5 :
    ltS1rem2b_boxOk 12 ⟨3351, 3359, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_6 :
    ltS1rem2b_boxOk 12 ⟨3359, 3367, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_7 :
    ltS1rem2b_boxOk 12 ⟨3367, 3383, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_8 :
    ltS1rem2b_boxOk 12 ⟨3383, 3399, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_9 :
    ltS1rem2b_boxOk 12 ⟨3399, 3415, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_10 :
    ltS1rem2b_boxOk 12 ⟨3415, 3431, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_11 :
    ltS1rem2b_boxOk 12 ⟨3431, 3447, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_12 :
    ltS1rem2b_boxOk 12 ⟨3447, 3463, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_13 :
    ltS1rem2b_boxOk 12 ⟨3463, 3479, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_14 :
    ltS1rem2b_boxOk 12 ⟨3479, 3495, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_15 :
    ltS1rem2b_boxOk 12 ⟨3495, 3511, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_16 :
    ltS1rem2b_boxOk 12 ⟨3511, 3543, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_17 :
    ltS1rem2b_boxOk 12 ⟨3543, 3575, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_18 :
    ltS1rem2b_boxOk 12 ⟨3575, 3607, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_19 :
    ltS1rem2b_boxOk 12 ⟨3607, 3639, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_20 :
    ltS1rem2b_boxOk 12 ⟨3639, 3671, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_21 :
    ltS1rem2b_boxOk 12 ⟨3671, 3703, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_22 :
    ltS1rem2b_boxOk 12 ⟨3703, 3735, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_23 :
    ltS1rem2b_boxOk 12 ⟨3735, 3767, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_24 :
    ltS1rem2b_boxOk 12 ⟨3767, 3799, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_25 :
    ltS1rem2b_boxOk 12 ⟨3799, 3831, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_26 :
    ltS1rem2b_boxOk 12 ⟨3831, 3863, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_27 :
    ltS1rem2b_boxOk 12 ⟨3863, 3895, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_28 :
    ltS1rem2b_boxOk 12 ⟨3895, 3927, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_29 :
    ltS1rem2b_boxOk 12 ⟨3927, 3991, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_30 :
    ltS1rem2b_boxOk 12 ⟨3991, 4055, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_31 :
    ltS1rem2b_boxOk 12 ⟨4055, 4119, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_32 :
    ltS1rem2b_boxOk 12 ⟨4119, 4183, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_33 :
    ltS1rem2b_boxOk 12 ⟨4183, 4247, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_34 :
    ltS1rem2b_boxOk 12 ⟨4247, 4311, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_35 :
    ltS1rem2b_boxOk 12 ⟨4311, 4375, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_36 :
    ltS1rem2b_boxOk 12 ⟨4375, 4439, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_37 :
    ltS1rem2b_boxOk 12 ⟨4439, 4503, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_38 :
    ltS1rem2b_boxOk 12 ⟨4503, 4567, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_39 :
    ltS1rem2b_boxOk 12 ⟨4567, 4631, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_40 :
    ltS1rem2b_boxOk 12 ⟨4631, 4695, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_41 :
    ltS1rem2b_boxOk 12 ⟨4695, 4823, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_42 :
    ltS1rem2b_boxOk 12 ⟨4823, 4951, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_43 :
    ltS1rem2b_boxOk 12 ⟨4951, 5079, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_44 :
    ltS1rem2b_boxOk 12 ⟨5079, 5207, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_45 :
    ltS1rem2b_boxOk 12 ⟨5207, 5335, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_46 :
    ltS1rem2b_boxOk 12 ⟨5335, 5463, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_47 :
    ltS1rem2b_boxOk 12 ⟨5463, 5591, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_48 :
    ltS1rem2b_boxOk 12 ⟨5591, 5719, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_49 :
    ltS1rem2b_boxOk 12 ⟨5719, 5847, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_50 :
    ltS1rem2b_boxOk 12 ⟨5847, 5975, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_51 :
    ltS1rem2b_boxOk 12 ⟨5975, 6231, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_52 :
    ltS1rem2b_boxOk 12 ⟨6231, 6487, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_53 :
    ltS1rem2b_boxOk 12 ⟨6487, 6743, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_54 :
    ltS1rem2b_boxOk 12 ⟨6743, 6999, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_55 :
    ltS1rem2b_boxOk 12 ⟨6999, 7255, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_56 :
    ltS1rem2b_boxOk 12 ⟨7255, 7511, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_57 :
    ltS1rem2b_boxOk 12 ⟨7511, 7767, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_58 :
    ltS1rem2b_boxOk 12 ⟨7767, 8023, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_59 :
    ltS1rem2b_boxOk 12 ⟨8023, 8279, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_60 :
    ltS1rem2b_boxOk 12 ⟨8279, 8535, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_61 :
    ltS1rem2b_boxOk 12 ⟨8535, 9047, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_62 :
    ltS1rem2b_boxOk 12 ⟨9047, 9559, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_63 :
    ltS1rem2b_boxOk 12 ⟨9559, 10071, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_64 :
    ltS1rem2b_boxOk 12 ⟨10071, 10583, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_65 :
    ltS1rem2b_boxOk 12 ⟨10583, 11095, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_66 :
    ltS1rem2b_boxOk 12 ⟨11095, 11607, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_67 :
    ltS1rem2b_boxOk 12 ⟨11607, 12119, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_68 :
    ltS1rem2b_boxOk 12 ⟨12119, 12631, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_69 :
    ltS1rem2b_boxOk 12 ⟨12631, 13143, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_70 :
    ltS1rem2b_boxOk 12 ⟨13143, 14167, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_71 :
    ltS1rem2b_boxOk 12 ⟨28334, 29527, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp12_72 :
    ltS1rem2b_boxOk 12 ⟨29527, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2b_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      12 60 1 13 1 ltS1rem2b_sp12_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp12_72 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2b_sp14_0 :
    ltS1rem2b_boxOk 14 ⟨240, 241, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_1 :
    ltS1rem2b_boxOk 14 ⟨241, 242, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_2 :
    ltS1rem2b_boxOk 14 ⟨242, 243, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_3 :
    ltS1rem2b_boxOk 14 ⟨243, 244, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_4 :
    ltS1rem2b_boxOk 14 ⟨244, 245, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_5 :
    ltS1rem2b_boxOk 14 ⟨245, 247, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_6 :
    ltS1rem2b_boxOk 14 ⟨247, 249, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_7 :
    ltS1rem2b_boxOk 14 ⟨249, 251, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_8 :
    ltS1rem2b_boxOk 14 ⟨251, 253, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_9 :
    ltS1rem2b_boxOk 14 ⟨253, 255, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_10 :
    ltS1rem2b_boxOk 14 ⟨255, 257, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_11 :
    ltS1rem2b_boxOk 14 ⟨257, 259, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_12 :
    ltS1rem2b_boxOk 14 ⟨259, 261, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_13 :
    ltS1rem2b_boxOk 14 ⟨261, 263, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_14 :
    ltS1rem2b_boxOk 14 ⟨263, 265, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_15 :
    ltS1rem2b_boxOk 14 ⟨265, 269, 16, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_16 :
    ltS1rem2b_boxOk 14 ⟨269, 273, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_17 :
    ltS1rem2b_boxOk 14 ⟨273, 277, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_18 :
    ltS1rem2b_boxOk 14 ⟨277, 281, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_19 :
    ltS1rem2b_boxOk 14 ⟨281, 285, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_20 :
    ltS1rem2b_boxOk 14 ⟨285, 289, 16, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_21 :
    ltS1rem2b_boxOk 14 ⟨289, 293, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_22 :
    ltS1rem2b_boxOk 14 ⟨293, 297, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_23 :
    ltS1rem2b_boxOk 14 ⟨297, 301, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_24 :
    ltS1rem2b_boxOk 14 ⟨301, 305, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_25 :
    ltS1rem2b_boxOk 14 ⟨305, 309, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_26 :
    ltS1rem2b_boxOk 14 ⟨309, 313, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_27 :
    ltS1rem2b_boxOk 14 ⟨313, 321, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_28 :
    ltS1rem2b_boxOk 14 ⟨321, 329, 16, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_29 :
    ltS1rem2b_boxOk 14 ⟨329, 337, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_30 :
    ltS1rem2b_boxOk 14 ⟨337, 345, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_31 :
    ltS1rem2b_boxOk 14 ⟨345, 353, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_32 :
    ltS1rem2b_boxOk 14 ⟨353, 361, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_33 :
    ltS1rem2b_boxOk 14 ⟨361, 369, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_34 :
    ltS1rem2b_boxOk 14 ⟨369, 377, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_35 :
    ltS1rem2b_boxOk 14 ⟨377, 385, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_36 :
    ltS1rem2b_boxOk 14 ⟨385, 393, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_37 :
    ltS1rem2b_boxOk 14 ⟨393, 409, 16, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_38 :
    ltS1rem2b_boxOk 14 ⟨409, 425, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_39 :
    ltS1rem2b_boxOk 14 ⟨425, 441, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_40 :
    ltS1rem2b_boxOk 14 ⟨441, 457, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_41 :
    ltS1rem2b_boxOk 14 ⟨457, 473, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_42 :
    ltS1rem2b_boxOk 14 ⟨473, 489, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_43 :
    ltS1rem2b_boxOk 14 ⟨489, 505, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_44 :
    ltS1rem2b_boxOk 14 ⟨505, 521, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_45 :
    ltS1rem2b_boxOk 14 ⟨521, 537, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_46 :
    ltS1rem2b_boxOk 14 ⟨537, 569, 16, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_47 :
    ltS1rem2b_boxOk 14 ⟨569, 601, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_48 :
    ltS1rem2b_boxOk 14 ⟨601, 633, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_49 :
    ltS1rem2b_boxOk 14 ⟨633, 665, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_50 :
    ltS1rem2b_boxOk 14 ⟨665, 697, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_51 :
    ltS1rem2b_boxOk 14 ⟨697, 729, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_52 :
    ltS1rem2b_boxOk 14 ⟨729, 761, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_53 :
    ltS1rem2b_boxOk 14 ⟨761, 793, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_54 :
    ltS1rem2b_boxOk 14 ⟨793, 825, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_55 :
    ltS1rem2b_boxOk 14 ⟨825, 889, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp14_56 :
    ltS1rem2b_boxOk 14 ⟨889, 960, 16, 3, 3, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2b_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      14 60 1 15 1 ltS1rem2b_sp14_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp14_56 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2b_sp16_0 :
    ltS1rem2b_boxOk 16 ⟨272, 273, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_1 :
    ltS1rem2b_boxOk 16 ⟨273, 275, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_2 :
    ltS1rem2b_boxOk 16 ⟨275, 277, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_3 :
    ltS1rem2b_boxOk 16 ⟨277, 279, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_4 :
    ltS1rem2b_boxOk 16 ⟨279, 281, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_5 :
    ltS1rem2b_boxOk 16 ⟨281, 283, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_6 :
    ltS1rem2b_boxOk 16 ⟨283, 285, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_7 :
    ltS1rem2b_boxOk 16 ⟨285, 287, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_8 :
    ltS1rem2b_boxOk 16 ⟨287, 289, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_9 :
    ltS1rem2b_boxOk 16 ⟨289, 293, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_10 :
    ltS1rem2b_boxOk 16 ⟨293, 297, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_11 :
    ltS1rem2b_boxOk 16 ⟨297, 301, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_12 :
    ltS1rem2b_boxOk 16 ⟨301, 305, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_13 :
    ltS1rem2b_boxOk 16 ⟨305, 309, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_14 :
    ltS1rem2b_boxOk 16 ⟨309, 313, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_15 :
    ltS1rem2b_boxOk 16 ⟨313, 317, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_16 :
    ltS1rem2b_boxOk 16 ⟨317, 321, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_17 :
    ltS1rem2b_boxOk 16 ⟨321, 325, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_18 :
    ltS1rem2b_boxOk 16 ⟨325, 329, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_19 :
    ltS1rem2b_boxOk 16 ⟨329, 337, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_20 :
    ltS1rem2b_boxOk 16 ⟨337, 345, 16, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_21 :
    ltS1rem2b_boxOk 16 ⟨345, 353, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_22 :
    ltS1rem2b_boxOk 16 ⟨353, 361, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_23 :
    ltS1rem2b_boxOk 16 ⟨361, 369, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_24 :
    ltS1rem2b_boxOk 16 ⟨369, 377, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_25 :
    ltS1rem2b_boxOk 16 ⟨377, 385, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_26 :
    ltS1rem2b_boxOk 16 ⟨385, 393, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_27 :
    ltS1rem2b_boxOk 16 ⟨393, 401, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_28 :
    ltS1rem2b_boxOk 16 ⟨401, 409, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_29 :
    ltS1rem2b_boxOk 16 ⟨409, 425, 16, 18, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_30 :
    ltS1rem2b_boxOk 16 ⟨425, 441, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_31 :
    ltS1rem2b_boxOk 16 ⟨441, 457, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_32 :
    ltS1rem2b_boxOk 16 ⟨457, 473, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_33 :
    ltS1rem2b_boxOk 16 ⟨473, 489, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_34 :
    ltS1rem2b_boxOk 16 ⟨489, 505, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_35 :
    ltS1rem2b_boxOk 16 ⟨505, 521, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_36 :
    ltS1rem2b_boxOk 16 ⟨521, 537, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_37 :
    ltS1rem2b_boxOk 16 ⟨537, 553, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_38 :
    ltS1rem2b_boxOk 16 ⟨553, 585, 16, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_39 :
    ltS1rem2b_boxOk 16 ⟨585, 617, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_40 :
    ltS1rem2b_boxOk 16 ⟨617, 649, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_41 :
    ltS1rem2b_boxOk 16 ⟨649, 681, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_42 :
    ltS1rem2b_boxOk 16 ⟨681, 713, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_43 :
    ltS1rem2b_boxOk 16 ⟨713, 745, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_44 :
    ltS1rem2b_boxOk 16 ⟨745, 777, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_45 :
    ltS1rem2b_boxOk 16 ⟨777, 809, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_46 :
    ltS1rem2b_boxOk 16 ⟨809, 841, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_47 :
    ltS1rem2b_boxOk 16 ⟨841, 905, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp16_48 :
    ltS1rem2b_boxOk 16 ⟨905, 960, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2b_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      16 60 1 17 1 ltS1rem2b_sp16_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp16_48 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
