/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaCore

/-!
# Single Spin Chunk 5 for `[0.501125, 0.5013125] (Δ_ε ≥ 1.0899)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS1abba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abba_sp12_0 :
    ltS1abba_boxOk 12 ⟨3328, 3329, 256, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_1 :
    ltS1abba_boxOk 12 ⟨3329, 3331, 256, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_2 :
    ltS1abba_boxOk 12 ⟨3331, 3333, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_3 :
    ltS1abba_boxOk 12 ⟨3333, 3335, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_4 :
    ltS1abba_boxOk 12 ⟨3335, 3339, 256, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_5 :
    ltS1abba_boxOk 12 ⟨3339, 3343, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_6 :
    ltS1abba_boxOk 12 ⟨3343, 3347, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_7 :
    ltS1abba_boxOk 12 ⟨3347, 3351, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_8 :
    ltS1abba_boxOk 12 ⟨3351, 3355, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_9 :
    ltS1abba_boxOk 12 ⟨3355, 3359, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_10 :
    ltS1abba_boxOk 12 ⟨3359, 3363, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_11 :
    ltS1abba_boxOk 12 ⟨3363, 3371, 256, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_12 :
    ltS1abba_boxOk 12 ⟨3371, 3379, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_13 :
    ltS1abba_boxOk 12 ⟨3379, 3387, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_14 :
    ltS1abba_boxOk 12 ⟨3387, 3395, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_15 :
    ltS1abba_boxOk 12 ⟨3395, 3403, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_16 :
    ltS1abba_boxOk 12 ⟨3403, 3411, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_17 :
    ltS1abba_boxOk 12 ⟨3411, 3419, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_18 :
    ltS1abba_boxOk 12 ⟨3419, 3427, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_19 :
    ltS1abba_boxOk 12 ⟨3427, 3435, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_20 :
    ltS1abba_boxOk 12 ⟨3435, 3443, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_21 :
    ltS1abba_boxOk 12 ⟨3443, 3451, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_22 :
    ltS1abba_boxOk 12 ⟨3451, 3459, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_23 :
    ltS1abba_boxOk 12 ⟨3459, 3467, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_24 :
    ltS1abba_boxOk 12 ⟨3467, 3483, 256, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_25 :
    ltS1abba_boxOk 12 ⟨3483, 3499, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_26 :
    ltS1abba_boxOk 12 ⟨3499, 3515, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_27 :
    ltS1abba_boxOk 12 ⟨3515, 3531, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_28 :
    ltS1abba_boxOk 12 ⟨3531, 3547, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_29 :
    ltS1abba_boxOk 12 ⟨3547, 3563, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_30 :
    ltS1abba_boxOk 12 ⟨3563, 3579, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_31 :
    ltS1abba_boxOk 12 ⟨3579, 3595, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_32 :
    ltS1abba_boxOk 12 ⟨3595, 3611, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_33 :
    ltS1abba_boxOk 12 ⟨3611, 3627, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_34 :
    ltS1abba_boxOk 12 ⟨3627, 3643, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_35 :
    ltS1abba_boxOk 12 ⟨3643, 3659, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_36 :
    ltS1abba_boxOk 12 ⟨3659, 3675, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_37 :
    ltS1abba_boxOk 12 ⟨3675, 3691, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_38 :
    ltS1abba_boxOk 12 ⟨3691, 3707, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_39 :
    ltS1abba_boxOk 12 ⟨3707, 3723, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_40 :
    ltS1abba_boxOk 12 ⟨3723, 3739, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_41 :
    ltS1abba_boxOk 12 ⟨3739, 3755, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_42 :
    ltS1abba_boxOk 12 ⟨3755, 3771, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_43 :
    ltS1abba_boxOk 12 ⟨3771, 3787, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_44 :
    ltS1abba_boxOk 12 ⟨3787, 3803, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_45 :
    ltS1abba_boxOk 12 ⟨3803, 3819, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_46 :
    ltS1abba_boxOk 12 ⟨3819, 3835, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_47 :
    ltS1abba_boxOk 12 ⟨3835, 3851, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_48 :
    ltS1abba_boxOk 12 ⟨3851, 3867, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_49 :
    ltS1abba_boxOk 12 ⟨3867, 3883, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_50 :
    ltS1abba_boxOk 12 ⟨3883, 3915, 256, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_51 :
    ltS1abba_boxOk 12 ⟨3915, 3947, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_52 :
    ltS1abba_boxOk 12 ⟨3947, 3979, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_53 :
    ltS1abba_boxOk 12 ⟨3979, 4011, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_54 :
    ltS1abba_boxOk 12 ⟨4011, 4043, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_55 :
    ltS1abba_boxOk 12 ⟨4043, 4075, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_56 :
    ltS1abba_boxOk 12 ⟨4075, 4107, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_57 :
    ltS1abba_boxOk 12 ⟨4107, 4139, 256, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_58 :
    ltS1abba_boxOk 12 ⟨4139, 4171, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_59 :
    ltS1abba_boxOk 12 ⟨4171, 4203, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_60 :
    ltS1abba_boxOk 12 ⟨4203, 4235, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_61 :
    ltS1abba_boxOk 12 ⟨4235, 4267, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_62 :
    ltS1abba_boxOk 12 ⟨4267, 4299, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_63 :
    ltS1abba_boxOk 12 ⟨4299, 4331, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_64 :
    ltS1abba_boxOk 12 ⟨4331, 4363, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_65 :
    ltS1abba_boxOk 12 ⟨4363, 4395, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_66 :
    ltS1abba_boxOk 12 ⟨4395, 4459, 256, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_67 :
    ltS1abba_boxOk 12 ⟨4459, 4523, 256, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_68 :
    ltS1abba_boxOk 12 ⟨4523, 4587, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_69 :
    ltS1abba_boxOk 12 ⟨4587, 4651, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_70 :
    ltS1abba_boxOk 12 ⟨4651, 4715, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_71 :
    ltS1abba_boxOk 12 ⟨4715, 4779, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_72 :
    ltS1abba_boxOk 12 ⟨4779, 4843, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_73 :
    ltS1abba_boxOk 12 ⟨4843, 4907, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_74 :
    ltS1abba_boxOk 12 ⟨4907, 4971, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_75 :
    ltS1abba_boxOk 12 ⟨4971, 5035, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_76 :
    ltS1abba_boxOk 12 ⟨5035, 5099, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_77 :
    ltS1abba_boxOk 12 ⟨5099, 5227, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_78 :
    ltS1abba_boxOk 12 ⟨5227, 5355, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_79 :
    ltS1abba_boxOk 12 ⟨5355, 5483, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_80 :
    ltS1abba_boxOk 12 ⟨5483, 5611, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_81 :
    ltS1abba_boxOk 12 ⟨5611, 5739, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_82 :
    ltS1abba_boxOk 12 ⟨5739, 5867, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_83 :
    ltS1abba_boxOk 12 ⟨5867, 5995, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_84 :
    ltS1abba_boxOk 12 ⟨5995, 6123, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_85 :
    ltS1abba_boxOk 12 ⟨6123, 6251, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_86 :
    ltS1abba_boxOk 12 ⟨6251, 6379, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_87 :
    ltS1abba_boxOk 12 ⟨6379, 6635, 256, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_88 :
    ltS1abba_boxOk 12 ⟨6635, 6891, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_89 :
    ltS1abba_boxOk 12 ⟨6891, 7147, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_90 :
    ltS1abba_boxOk 12 ⟨7147, 7403, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_91 :
    ltS1abba_boxOk 12 ⟨7403, 7659, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_92 :
    ltS1abba_boxOk 12 ⟨7659, 7915, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_93 :
    ltS1abba_boxOk 12 ⟨7915, 8171, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_94 :
    ltS1abba_boxOk 12 ⟨8171, 8427, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_95 :
    ltS1abba_boxOk 12 ⟨8427, 8683, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_96 :
    ltS1abba_boxOk 12 ⟨8683, 9195, 256, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_97 :
    ltS1abba_boxOk 12 ⟨9195, 9707, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_98 :
    ltS1abba_boxOk 12 ⟨9707, 10240, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      12 40 1
      4203 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      12 40 1
      13 1 (ltS1abba_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_59 <|
  hr
private theorem ltS1abba_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      12 40 1
      4203 256 ltS1abba_sp12_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp12_98 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1abba_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      12 40 1
      13 1 ltS1abba_sp12_boxes = true :=
  ltS1abba_sp12_ok_s0 <|
  ltS1abba_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
