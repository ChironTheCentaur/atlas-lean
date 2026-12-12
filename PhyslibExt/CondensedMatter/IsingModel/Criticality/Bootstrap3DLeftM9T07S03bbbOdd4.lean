/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03bbbCore

/-!
# Mixed Odd Chunk 4 for `[0.516875,0.517]x[1.397875,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t07s_03bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03bbb_od4_0 :
    m9t07s_03bbb_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_1 :
    m9t07s_03bbb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_2 :
    m9t07s_03bbb_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_3 :
    m9t07s_03bbb_odBoxOk 4
      ⟨42, 43, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_4 :
    m9t07s_03bbb_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_5 :
    m9t07s_03bbb_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_6 :
    m9t07s_03bbb_odBoxOk 4
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_7 :
    m9t07s_03bbb_odBoxOk 4
      ⟨177, 179, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_8 :
    m9t07s_03bbb_odBoxOk 4
      ⟨179, 181, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_9 :
    m9t07s_03bbb_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_10 :
    m9t07s_03bbb_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_11 :
    m9t07s_03bbb_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_12 :
    m9t07s_03bbb_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_13 :
    m9t07s_03bbb_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_14 :
    m9t07s_03bbb_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_15 :
    m9t07s_03bbb_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_16 :
    m9t07s_03bbb_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_17 :
    m9t07s_03bbb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_18 :
    m9t07s_03bbb_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_19 :
    m9t07s_03bbb_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_20 :
    m9t07s_03bbb_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_21 :
    m9t07s_03bbb_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_22 :
    m9t07s_03bbb_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_23 :
    m9t07s_03bbb_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_24 :
    m9t07s_03bbb_odBoxOk 4
      ⟨388, 389, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_25 :
    m9t07s_03bbb_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_26 :
    m9t07s_03bbb_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_27 :
    m9t07s_03bbb_odBoxOk 4
      ⟨780, 781, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_28 :
    m9t07s_03bbb_odBoxOk 4
      ⟨781, 782, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_29 :
    m9t07s_03bbb_odBoxOk 4
      ⟨1564, 1565, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_30 :
    m9t07s_03bbb_odBoxOk 4
      ⟨1565, 1566, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_31 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3132, 3133, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_32 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3133, 3134, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_33 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3134, 3135, 512, 48, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_34 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3135, 3136, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_35 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3136, 3137, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_36 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3137, 3139, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_37 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3139, 3141, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_38 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3141, 3145, 512, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_39 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3145, 3149, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_40 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3149, 3153, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_41 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3153, 3161, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_42 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3161, 3169, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_43 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3169, 3177, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_44 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3177, 3185, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_45 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3185, 3193, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_46 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3193, 3209, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_47 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3209, 3225, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_48 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3225, 3241, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_49 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3241, 3257, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_50 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3257, 3273, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_51 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3273, 3289, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_52 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3289, 3321, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_53 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3321, 3353, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_54 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3353, 3385, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_55 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3385, 3417, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_56 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3417, 3449, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_57 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3449, 3481, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_58 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3481, 3513, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_59 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3513, 3545, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_60 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3545, 3577, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_61 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3577, 3609, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_62 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3609, 3641, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_63 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3641, 3705, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_64 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3705, 3769, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_65 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3769, 3833, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_66 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3833, 3897, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_67 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3897, 3961, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_68 :
    m9t07s_03bbb_odBoxOk 4
      ⟨3961, 4025, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_69 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4025, 4089, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_70 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4089, 4153, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_71 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4153, 4217, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_72 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4217, 4281, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_73 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4281, 4345, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_74 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4345, 4409, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_75 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4409, 4473, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_76 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4473, 4537, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_77 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4537, 4601, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_78 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4601, 4665, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_79 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4665, 4729, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_80 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4729, 4793, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_81 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4793, 4857, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_82 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4857, 4921, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_83 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4921, 4953, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_84 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4953, 4985, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_85 :
    m9t07s_03bbb_odBoxOk 4
      ⟨4985, 5017, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_86 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5017, 5049, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_87 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5049, 5081, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_88 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5081, 5113, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_89 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5113, 5145, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_90 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5145, 5177, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_91 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5177, 5209, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_92 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5209, 5241, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_93 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5241, 5273, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_94 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5273, 5305, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_95 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5305, 5337, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_96 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5337, 5369, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_97 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5369, 5401, 512, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_98 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5401, 5417, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_99 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5417, 5433, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_100 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5433, 5449, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_101 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5449, 5465, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_102 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5465, 5481, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_103 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5481, 5497, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_104 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5497, 5513, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_105 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5513, 5529, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_106 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5529, 5545, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_107 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5545, 5561, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_108 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5561, 5577, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_109 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5577, 5593, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_110 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5593, 5609, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_111 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5609, 5625, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_112 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5625, 5641, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_113 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5641, 5673, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_114 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5673, 5705, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_115 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5705, 5737, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_116 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5737, 5769, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_117 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5769, 5801, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_118 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5801, 5833, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_119 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5833, 5865, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_120 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5865, 5897, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_121 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5897, 5929, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_122 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5929, 5961, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_123 :
    m9t07s_03bbb_odBoxOk 4
      ⟨5961, 6025, 512, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_124 :
    m9t07s_03bbb_odBoxOk 4
      ⟨6025, 6089, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_125 :
    m9t07s_03bbb_odBoxOk 4
      ⟨6089, 6153, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_126 :
    m9t07s_03bbb_odBoxOk 4
      ⟨6153, 6217, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_127 :
    m9t07s_03bbb_odBoxOk 4
      ⟨6217, 6281, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_128 :
    m9t07s_03bbb_odBoxOk 4
      ⟨6281, 6345, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_129 :
    m9t07s_03bbb_odBoxOk 4
      ⟨6345, 6409, 512, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_130 :
    m9t07s_03bbb_odBoxOk 4
      ⟨6409, 6473, 512, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_131 :
    m9t07s_03bbb_odBoxOk 4
      ⟨6473, 6537, 512, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_132 :
    m9t07s_03bbb_odBoxOk 4
      ⟨6537, 6601, 512, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_133 :
    m9t07s_03bbb_odBoxOk 4
      ⟨6601, 6665, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_134 :
    m9t07s_03bbb_odBoxOk 4
      ⟨6665, 6729, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_135 :
    m9t07s_03bbb_odBoxOk 4
      ⟨6729, 6857, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_136 :
    m9t07s_03bbb_odBoxOk 4
      ⟨6857, 6985, 512, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_137 :
    m9t07s_03bbb_odBoxOk 4
      ⟨6985, 7113, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_138 :
    m9t07s_03bbb_odBoxOk 4
      ⟨7113, 7241, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_139 :
    m9t07s_03bbb_odBoxOk 4
      ⟨7241, 7369, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_140 :
    m9t07s_03bbb_odBoxOk 4
      ⟨7369, 7497, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_141 :
    m9t07s_03bbb_odBoxOk 4
      ⟨7497, 7625, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_142 :
    m9t07s_03bbb_odBoxOk 4
      ⟨7625, 7753, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_143 :
    m9t07s_03bbb_odBoxOk 4
      ⟨7753, 7881, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_144 :
    m9t07s_03bbb_odBoxOk 4
      ⟨7881, 8009, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_145 :
    m9t07s_03bbb_odBoxOk 4
      ⟨8009, 8137, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_146 :
    m9t07s_03bbb_odBoxOk 4
      ⟨8137, 8265, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_147 :
    m9t07s_03bbb_odBoxOk 4
      ⟨8265, 8393, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_148 :
    m9t07s_03bbb_odBoxOk 4
      ⟨8393, 8649, 512, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_149 :
    m9t07s_03bbb_odBoxOk 4
      ⟨8649, 8905, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_150 :
    m9t07s_03bbb_odBoxOk 4
      ⟨8905, 9161, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_151 :
    m9t07s_03bbb_odBoxOk 4
      ⟨9161, 9417, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_152 :
    m9t07s_03bbb_odBoxOk 4
      ⟨9417, 9673, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_153 :
    m9t07s_03bbb_odBoxOk 4
      ⟨9673, 9929, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_154 :
    m9t07s_03bbb_odBoxOk 4
      ⟨9929, 10185, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_155 :
    m9t07s_03bbb_odBoxOk 4
      ⟨10185, 10441, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_156 :
    m9t07s_03bbb_odBoxOk 4
      ⟨10441, 10697, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_157 :
    m9t07s_03bbb_odBoxOk 4
      ⟨10697, 10953, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_158 :
    m9t07s_03bbb_odBoxOk 4
      ⟨10953, 11209, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_159 :
    m9t07s_03bbb_odBoxOk 4
      ⟨11209, 11465, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_160 :
    m9t07s_03bbb_odBoxOk 4
      ⟨11465, 11721, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_161 :
    m9t07s_03bbb_odBoxOk 4
      ⟨11721, 11977, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_162 :
    m9t07s_03bbb_odBoxOk 4
      ⟨11977, 12233, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_163 :
    m9t07s_03bbb_odBoxOk 4
      ⟨12233, 12745, 512, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_164 :
    m9t07s_03bbb_odBoxOk 4
      ⟨12745, 13257, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_165 :
    m9t07s_03bbb_odBoxOk 4
      ⟨13257, 13769, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_166 :
    m9t07s_03bbb_odBoxOk 4
      ⟨13769, 14281, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_167 :
    m9t07s_03bbb_odBoxOk 4
      ⟨14281, 14793, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_168 :
    m9t07s_03bbb_odBoxOk 4
      ⟨14793, 15305, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_169 :
    m9t07s_03bbb_odBoxOk 4
      ⟨15305, 15817, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_170 :
    m9t07s_03bbb_odBoxOk 4
      ⟨15817, 16329, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_171 :
    m9t07s_03bbb_odBoxOk 4
      ⟨16329, 16841, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_172 :
    m9t07s_03bbb_odBoxOk 4
      ⟨16841, 17353, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_173 :
    m9t07s_03bbb_odBoxOk 4
      ⟨17353, 17865, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_174 :
    m9t07s_03bbb_odBoxOk 4
      ⟨17865, 18377, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_175 :
    m9t07s_03bbb_odBoxOk 4
      ⟨18377, 18889, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_176 :
    m9t07s_03bbb_odBoxOk 4
      ⟨18889, 19401, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_177 :
    m9t07s_03bbb_odBoxOk 4
      ⟨19401, 19913, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_178 :
    m9t07s_03bbb_odBoxOk 4
      ⟨19913, 20937, 512, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_179 :
    m9t07s_03bbb_odBoxOk 4
      ⟨20937, 21961, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_180 :
    m9t07s_03bbb_odBoxOk 4
      ⟨21961, 22985, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_181 :
    m9t07s_03bbb_odBoxOk 4
      ⟨45970, 47561, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_182 :
    m9t07s_03bbb_odBoxOk 4
      ⟨47561, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bbb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 4
      48 1
      3545 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 4
      48 1
      5 1 (m9t07s_03bbb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_59 <|
  hr
private theorem m9t07s_03bbb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 4
      48 1
      5865 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 4
      48 1
      3545 512 (m9t07s_03bbb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_119 <|
  hr
private theorem m9t07s_03bbb_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 4
      48 1
      21961 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 4
      48 1
      5865 512 (m9t07s_03bbb_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_179 <|
  hr
private theorem m9t07s_03bbb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 4
      48 1
      21961 512 m9t07s_03bbb_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bbb_od4_182 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07s_03bbb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bbb_pPos m9t07s_03bbb_pNeg m9t07s_03bbb_pPosCol m9t07s_03bbb_pNegCol
      4135 4136 11183 11184 8000 4
      48 1
      5 1 m9t07s_03bbb_od4_boxes = true :=
  m9t07s_03bbb_od4_ok_s0 <|
  m9t07s_03bbb_od4_ok_s1 <|
  m9t07s_03bbb_od4_ok_s2 <|
  m9t07s_03bbb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
