/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbbCore

/-!
# Single Spin Chunk 1 for `[0.5013125, 0.5015] (Δ_ε ≥ 1.0900)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS1abbb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abbb_sp4_0 :
    ltS1abbb_boxOk 4 ⟨5120, 5121, 1024, 18, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_1 :
    ltS1abbb_boxOk 4 ⟨5121, 5123, 1024, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_2 :
    ltS1abbb_boxOk 4 ⟨5123, 5127, 1024, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_3 :
    ltS1abbb_boxOk 4 ⟨5127, 5135, 1024, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_4 :
    ltS1abbb_boxOk 4 ⟨5135, 5151, 1024, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_5 :
    ltS1abbb_boxOk 4 ⟨5151, 5183, 1024, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_6 :
    ltS1abbb_boxOk 4 ⟨5183, 5215, 1024, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_7 :
    ltS1abbb_boxOk 4 ⟨5215, 5247, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_8 :
    ltS1abbb_boxOk 4 ⟨5247, 5279, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_9 :
    ltS1abbb_boxOk 4 ⟨5279, 5343, 1024, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_10 :
    ltS1abbb_boxOk 4 ⟨5343, 5407, 1024, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_11 :
    ltS1abbb_boxOk 4 ⟨5407, 5471, 1024, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_12 :
    ltS1abbb_boxOk 4 ⟨5471, 5535, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_13 :
    ltS1abbb_boxOk 4 ⟨5535, 5599, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_14 :
    ltS1abbb_boxOk 4 ⟨5599, 5663, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_15 :
    ltS1abbb_boxOk 4 ⟨5663, 5727, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_16 :
    ltS1abbb_boxOk 4 ⟨5727, 5791, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_17 :
    ltS1abbb_boxOk 4 ⟨5791, 5855, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_18 :
    ltS1abbb_boxOk 4 ⟨5855, 5919, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_19 :
    ltS1abbb_boxOk 4 ⟨5919, 5983, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_20 :
    ltS1abbb_boxOk 4 ⟨5983, 6047, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_21 :
    ltS1abbb_boxOk 4 ⟨6047, 6111, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_22 :
    ltS1abbb_boxOk 4 ⟨6111, 6175, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_23 :
    ltS1abbb_boxOk 4 ⟨6175, 6239, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_24 :
    ltS1abbb_boxOk 4 ⟨6239, 6303, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_25 :
    ltS1abbb_boxOk 4 ⟨6303, 6367, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_26 :
    ltS1abbb_boxOk 4 ⟨6367, 6431, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_27 :
    ltS1abbb_boxOk 4 ⟨6431, 6495, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_28 :
    ltS1abbb_boxOk 4 ⟨6495, 6559, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_29 :
    ltS1abbb_boxOk 4 ⟨6559, 6623, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_30 :
    ltS1abbb_boxOk 4 ⟨6623, 6687, 1024, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_31 :
    ltS1abbb_boxOk 4 ⟨6687, 6719, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_32 :
    ltS1abbb_boxOk 4 ⟨6719, 6751, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_33 :
    ltS1abbb_boxOk 4 ⟨6751, 6783, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_34 :
    ltS1abbb_boxOk 4 ⟨6783, 6815, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_35 :
    ltS1abbb_boxOk 4 ⟨6815, 6847, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_36 :
    ltS1abbb_boxOk 4 ⟨6847, 6879, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_37 :
    ltS1abbb_boxOk 4 ⟨6879, 6911, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_38 :
    ltS1abbb_boxOk 4 ⟨6911, 6943, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_39 :
    ltS1abbb_boxOk 4 ⟨6943, 6975, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_40 :
    ltS1abbb_boxOk 4 ⟨6975, 7007, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_41 :
    ltS1abbb_boxOk 4 ⟨7007, 7039, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_42 :
    ltS1abbb_boxOk 4 ⟨7039, 7071, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_43 :
    ltS1abbb_boxOk 4 ⟨7071, 7103, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_44 :
    ltS1abbb_boxOk 4 ⟨7103, 7135, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_45 :
    ltS1abbb_boxOk 4 ⟨7135, 7151, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_46 :
    ltS1abbb_boxOk 4 ⟨7151, 7167, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_47 :
    ltS1abbb_boxOk 4 ⟨7167, 7183, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_48 :
    ltS1abbb_boxOk 4 ⟨7183, 7199, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_49 :
    ltS1abbb_boxOk 4 ⟨7199, 7215, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_50 :
    ltS1abbb_boxOk 4 ⟨7215, 7231, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_51 :
    ltS1abbb_boxOk 4 ⟨7231, 7247, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_52 :
    ltS1abbb_boxOk 4 ⟨7247, 7263, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_53 :
    ltS1abbb_boxOk 4 ⟨7263, 7279, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_54 :
    ltS1abbb_boxOk 4 ⟨7279, 7295, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_55 :
    ltS1abbb_boxOk 4 ⟨7295, 7311, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_56 :
    ltS1abbb_boxOk 4 ⟨7311, 7327, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_57 :
    ltS1abbb_boxOk 4 ⟨7327, 7343, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_58 :
    ltS1abbb_boxOk 4 ⟨7343, 7359, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_59 :
    ltS1abbb_boxOk 4 ⟨7359, 7375, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_60 :
    ltS1abbb_boxOk 4 ⟨7375, 7391, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_61 :
    ltS1abbb_boxOk 4 ⟨7391, 7407, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_62 :
    ltS1abbb_boxOk 4 ⟨7407, 7423, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_63 :
    ltS1abbb_boxOk 4 ⟨7423, 7439, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_64 :
    ltS1abbb_boxOk 4 ⟨7439, 7455, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_65 :
    ltS1abbb_boxOk 4 ⟨7455, 7471, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_66 :
    ltS1abbb_boxOk 4 ⟨7471, 7487, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_67 :
    ltS1abbb_boxOk 4 ⟨7487, 7503, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_68 :
    ltS1abbb_boxOk 4 ⟨7503, 7519, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_69 :
    ltS1abbb_boxOk 4 ⟨7519, 7535, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_70 :
    ltS1abbb_boxOk 4 ⟨7535, 7551, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_71 :
    ltS1abbb_boxOk 4 ⟨7551, 7583, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_72 :
    ltS1abbb_boxOk 4 ⟨7583, 7615, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_73 :
    ltS1abbb_boxOk 4 ⟨7615, 7647, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_74 :
    ltS1abbb_boxOk 4 ⟨7647, 7679, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_75 :
    ltS1abbb_boxOk 4 ⟨7679, 7711, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_76 :
    ltS1abbb_boxOk 4 ⟨7711, 7743, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_77 :
    ltS1abbb_boxOk 4 ⟨7743, 7775, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_78 :
    ltS1abbb_boxOk 4 ⟨7775, 7807, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_79 :
    ltS1abbb_boxOk 4 ⟨7807, 7839, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_80 :
    ltS1abbb_boxOk 4 ⟨7839, 7871, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_81 :
    ltS1abbb_boxOk 4 ⟨7871, 7903, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_82 :
    ltS1abbb_boxOk 4 ⟨7903, 7935, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_83 :
    ltS1abbb_boxOk 4 ⟨7935, 7999, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_84 :
    ltS1abbb_boxOk 4 ⟨7999, 8063, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_85 :
    ltS1abbb_boxOk 4 ⟨8063, 8127, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_86 :
    ltS1abbb_boxOk 4 ⟨8127, 8191, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_87 :
    ltS1abbb_boxOk 4 ⟨8191, 8255, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_88 :
    ltS1abbb_boxOk 4 ⟨8255, 8319, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_89 :
    ltS1abbb_boxOk 4 ⟨8319, 8383, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_90 :
    ltS1abbb_boxOk 4 ⟨8383, 8447, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_91 :
    ltS1abbb_boxOk 4 ⟨8447, 8511, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_92 :
    ltS1abbb_boxOk 4 ⟨8511, 8575, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_93 :
    ltS1abbb_boxOk 4 ⟨8575, 8639, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_94 :
    ltS1abbb_boxOk 4 ⟨8639, 8703, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_95 :
    ltS1abbb_boxOk 4 ⟨8703, 8767, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_96 :
    ltS1abbb_boxOk 4 ⟨8767, 8831, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_97 :
    ltS1abbb_boxOk 4 ⟨8831, 8895, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_98 :
    ltS1abbb_boxOk 4 ⟨8895, 9023, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_99 :
    ltS1abbb_boxOk 4 ⟨9023, 9151, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_100 :
    ltS1abbb_boxOk 4 ⟨9151, 9279, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_101 :
    ltS1abbb_boxOk 4 ⟨9279, 9407, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_102 :
    ltS1abbb_boxOk 4 ⟨9407, 9535, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_103 :
    ltS1abbb_boxOk 4 ⟨9535, 9663, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_104 :
    ltS1abbb_boxOk 4 ⟨9663, 9791, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_105 :
    ltS1abbb_boxOk 4 ⟨9791, 9919, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_106 :
    ltS1abbb_boxOk 4 ⟨9919, 10047, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_107 :
    ltS1abbb_boxOk 4 ⟨10047, 10175, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_108 :
    ltS1abbb_boxOk 4 ⟨10175, 10303, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_109 :
    ltS1abbb_boxOk 4 ⟨10303, 10431, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_110 :
    ltS1abbb_boxOk 4 ⟨10431, 10559, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_111 :
    ltS1abbb_boxOk 4 ⟨10559, 10687, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_112 :
    ltS1abbb_boxOk 4 ⟨10687, 10815, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_113 :
    ltS1abbb_boxOk 4 ⟨10815, 10943, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_114 :
    ltS1abbb_boxOk 4 ⟨10943, 11071, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_115 :
    ltS1abbb_boxOk 4 ⟨11071, 11327, 1024, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_116 :
    ltS1abbb_boxOk 4 ⟨11327, 11583, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_117 :
    ltS1abbb_boxOk 4 ⟨11583, 11839, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_118 :
    ltS1abbb_boxOk 4 ⟨11839, 12095, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_119 :
    ltS1abbb_boxOk 4 ⟨12095, 12351, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_120 :
    ltS1abbb_boxOk 4 ⟨12351, 12607, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_121 :
    ltS1abbb_boxOk 4 ⟨12607, 12863, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_122 :
    ltS1abbb_boxOk 4 ⟨12863, 13119, 1024, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_123 :
    ltS1abbb_boxOk 4 ⟨13119, 13375, 1024, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_124 :
    ltS1abbb_boxOk 4 ⟨13375, 13631, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_125 :
    ltS1abbb_boxOk 4 ⟨13631, 13887, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_126 :
    ltS1abbb_boxOk 4 ⟨13887, 14143, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_127 :
    ltS1abbb_boxOk 4 ⟨14143, 14399, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_128 :
    ltS1abbb_boxOk 4 ⟨14399, 14655, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_129 :
    ltS1abbb_boxOk 4 ⟨14655, 14911, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_130 :
    ltS1abbb_boxOk 4 ⟨14911, 15423, 1024, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_131 :
    ltS1abbb_boxOk 4 ⟨15423, 15935, 1024, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_132 :
    ltS1abbb_boxOk 4 ⟨15935, 16447, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_133 :
    ltS1abbb_boxOk 4 ⟨16447, 16959, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_134 :
    ltS1abbb_boxOk 4 ⟨16959, 17471, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_135 :
    ltS1abbb_boxOk 4 ⟨17471, 17983, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_136 :
    ltS1abbb_boxOk 4 ⟨17983, 18495, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_137 :
    ltS1abbb_boxOk 4 ⟨18495, 19007, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_138 :
    ltS1abbb_boxOk 4 ⟨19007, 19519, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_139 :
    ltS1abbb_boxOk 4 ⟨19519, 20031, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_140 :
    ltS1abbb_boxOk 4 ⟨20031, 20543, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_141 :
    ltS1abbb_boxOk 4 ⟨20543, 21055, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_142 :
    ltS1abbb_boxOk 4 ⟨21055, 22079, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_143 :
    ltS1abbb_boxOk 4 ⟨22079, 23103, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_144 :
    ltS1abbb_boxOk 4 ⟨23103, 24127, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_145 :
    ltS1abbb_boxOk 4 ⟨24127, 25151, 1024, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_146 :
    ltS1abbb_boxOk 4 ⟨25151, 26175, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_147 :
    ltS1abbb_boxOk 4 ⟨26175, 27199, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_148 :
    ltS1abbb_boxOk 4 ⟨27199, 28223, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_149 :
    ltS1abbb_boxOk 4 ⟨28223, 29247, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_150 :
    ltS1abbb_boxOk 4 ⟨29247, 30271, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_151 :
    ltS1abbb_boxOk 4 ⟨30271, 31295, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_152 :
    ltS1abbb_boxOk 4 ⟨31295, 33343, 1024, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_153 :
    ltS1abbb_boxOk 4 ⟨33343, 35391, 1024, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_154 :
    ltS1abbb_boxOk 4 ⟨35391, 37439, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_155 :
    ltS1abbb_boxOk 4 ⟨74878, 78399, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_156 :
    ltS1abbb_boxOk 4 ⟨78399, 81920, 2048, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      4 40 1
      7375 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      4 40 1
      5 1 (ltS1abbb_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_59 <|
  hr
private theorem ltS1abbb_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      4 40 1
      12351 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      4 40 1
      7375 1024 (ltS1abbb_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_119 <|
  hr
private theorem ltS1abbb_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      4 40 1
      12351 1024 ltS1abbb_sp4_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp4_156 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1abbb_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      4 40 1
      5 1 ltS1abbb_sp4_boxes = true :=
  ltS1abbb_sp4_ok_s0 <|
  ltS1abbb_sp4_ok_s1 <|
  ltS1abbb_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
