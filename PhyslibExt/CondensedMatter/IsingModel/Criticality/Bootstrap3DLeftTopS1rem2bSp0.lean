/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2bCore

/-!
# Single Spin Chunk 0 for `[0.5028125, 0.5030] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS1rem2b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem2b_sp2_0 :
    ltS1rem2b_boxOk 2 ⟨3072, 3073, 1024, 29, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_1 :
    ltS1rem2b_boxOk 2 ⟨3073, 3075, 1024, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_2 :
    ltS1rem2b_boxOk 2 ⟨3075, 3079, 1024, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_3 :
    ltS1rem2b_boxOk 2 ⟨3079, 3087, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_4 :
    ltS1rem2b_boxOk 2 ⟨3087, 3103, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_5 :
    ltS1rem2b_boxOk 2 ⟨3103, 3135, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_6 :
    ltS1rem2b_boxOk 2 ⟨3135, 3199, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_7 :
    ltS1rem2b_boxOk 2 ⟨3199, 3263, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_8 :
    ltS1rem2b_boxOk 2 ⟨3263, 3327, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_9 :
    ltS1rem2b_boxOk 2 ⟨3327, 3391, 1024, 29, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_10 :
    ltS1rem2b_boxOk 2 ⟨3391, 3519, 1024, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_11 :
    ltS1rem2b_boxOk 2 ⟨3519, 3647, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_12 :
    ltS1rem2b_boxOk 2 ⟨3647, 3775, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_13 :
    ltS1rem2b_boxOk 2 ⟨3775, 3903, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_14 :
    ltS1rem2b_boxOk 2 ⟨3903, 4031, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_15 :
    ltS1rem2b_boxOk 2 ⟨4031, 4159, 1024, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_16 :
    ltS1rem2b_boxOk 2 ⟨4159, 4287, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_17 :
    ltS1rem2b_boxOk 2 ⟨4287, 4415, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_18 :
    ltS1rem2b_boxOk 2 ⟨4415, 4543, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_19 :
    ltS1rem2b_boxOk 2 ⟨4543, 4671, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_20 :
    ltS1rem2b_boxOk 2 ⟨4671, 4799, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_21 :
    ltS1rem2b_boxOk 2 ⟨4799, 4927, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_22 :
    ltS1rem2b_boxOk 2 ⟨4927, 5055, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_23 :
    ltS1rem2b_boxOk 2 ⟨5055, 5183, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_24 :
    ltS1rem2b_boxOk 2 ⟨5183, 5311, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_25 :
    ltS1rem2b_boxOk 2 ⟨5311, 5375, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_26 :
    ltS1rem2b_boxOk 2 ⟨5375, 5439, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_27 :
    ltS1rem2b_boxOk 2 ⟨5439, 5503, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_28 :
    ltS1rem2b_boxOk 2 ⟨5503, 5567, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_29 :
    ltS1rem2b_boxOk 2 ⟨5567, 5631, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_30 :
    ltS1rem2b_boxOk 2 ⟨5631, 5695, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_31 :
    ltS1rem2b_boxOk 2 ⟨5695, 5759, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_32 :
    ltS1rem2b_boxOk 2 ⟨5759, 5823, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_33 :
    ltS1rem2b_boxOk 2 ⟨5823, 5887, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_34 :
    ltS1rem2b_boxOk 2 ⟨5887, 5951, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_35 :
    ltS1rem2b_boxOk 2 ⟨5951, 6015, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_36 :
    ltS1rem2b_boxOk 2 ⟨6015, 6079, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_37 :
    ltS1rem2b_boxOk 2 ⟨6079, 6143, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_38 :
    ltS1rem2b_boxOk 2 ⟨6143, 6175, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_39 :
    ltS1rem2b_boxOk 2 ⟨6175, 6207, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_40 :
    ltS1rem2b_boxOk 2 ⟨6207, 6239, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_41 :
    ltS1rem2b_boxOk 2 ⟨6239, 6271, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_42 :
    ltS1rem2b_boxOk 2 ⟨6271, 6303, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_43 :
    ltS1rem2b_boxOk 2 ⟨6303, 6335, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_44 :
    ltS1rem2b_boxOk 2 ⟨6335, 6367, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_45 :
    ltS1rem2b_boxOk 2 ⟨6367, 6399, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_46 :
    ltS1rem2b_boxOk 2 ⟨6399, 6431, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_47 :
    ltS1rem2b_boxOk 2 ⟨6431, 6463, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_48 :
    ltS1rem2b_boxOk 2 ⟨6463, 6495, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_49 :
    ltS1rem2b_boxOk 2 ⟨6495, 6527, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_50 :
    ltS1rem2b_boxOk 2 ⟨6527, 6559, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_51 :
    ltS1rem2b_boxOk 2 ⟨6559, 6591, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_52 :
    ltS1rem2b_boxOk 2 ⟨6591, 6623, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_53 :
    ltS1rem2b_boxOk 2 ⟨6623, 6655, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_54 :
    ltS1rem2b_boxOk 2 ⟨6655, 6687, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_55 :
    ltS1rem2b_boxOk 2 ⟨6687, 6719, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_56 :
    ltS1rem2b_boxOk 2 ⟨6719, 6751, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_57 :
    ltS1rem2b_boxOk 2 ⟨6751, 6815, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_58 :
    ltS1rem2b_boxOk 2 ⟨6815, 6879, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_59 :
    ltS1rem2b_boxOk 2 ⟨6879, 6943, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_60 :
    ltS1rem2b_boxOk 2 ⟨6943, 7007, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_61 :
    ltS1rem2b_boxOk 2 ⟨7007, 7071, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_62 :
    ltS1rem2b_boxOk 2 ⟨7071, 7135, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_63 :
    ltS1rem2b_boxOk 2 ⟨7135, 7199, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_64 :
    ltS1rem2b_boxOk 2 ⟨7199, 7263, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_65 :
    ltS1rem2b_boxOk 2 ⟨7263, 7327, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_66 :
    ltS1rem2b_boxOk 2 ⟨7327, 7391, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_67 :
    ltS1rem2b_boxOk 2 ⟨7391, 7455, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_68 :
    ltS1rem2b_boxOk 2 ⟨7455, 7583, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_69 :
    ltS1rem2b_boxOk 2 ⟨7583, 7711, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_70 :
    ltS1rem2b_boxOk 2 ⟨7711, 7839, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_71 :
    ltS1rem2b_boxOk 2 ⟨7839, 7967, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_72 :
    ltS1rem2b_boxOk 2 ⟨7967, 8095, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_73 :
    ltS1rem2b_boxOk 2 ⟨8095, 8223, 1024, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_74 :
    ltS1rem2b_boxOk 2 ⟨8223, 8351, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_75 :
    ltS1rem2b_boxOk 2 ⟨8351, 8479, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_76 :
    ltS1rem2b_boxOk 2 ⟨8479, 8607, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_77 :
    ltS1rem2b_boxOk 2 ⟨8607, 8735, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_78 :
    ltS1rem2b_boxOk 2 ⟨8735, 8863, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_79 :
    ltS1rem2b_boxOk 2 ⟨8863, 8991, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_80 :
    ltS1rem2b_boxOk 2 ⟨8991, 9119, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_81 :
    ltS1rem2b_boxOk 2 ⟨9119, 9247, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_82 :
    ltS1rem2b_boxOk 2 ⟨9247, 9375, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_83 :
    ltS1rem2b_boxOk 2 ⟨9375, 9631, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_84 :
    ltS1rem2b_boxOk 2 ⟨9631, 9887, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_85 :
    ltS1rem2b_boxOk 2 ⟨9887, 10143, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_86 :
    ltS1rem2b_boxOk 2 ⟨10143, 10399, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_87 :
    ltS1rem2b_boxOk 2 ⟨10399, 10655, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_88 :
    ltS1rem2b_boxOk 2 ⟨10655, 10911, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_89 :
    ltS1rem2b_boxOk 2 ⟨10911, 11167, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_90 :
    ltS1rem2b_boxOk 2 ⟨11167, 11423, 1024, 25, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_91 :
    ltS1rem2b_boxOk 2 ⟨11423, 11679, 1024, 25, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_92 :
    ltS1rem2b_boxOk 2 ⟨11679, 11935, 1024, 25, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_93 :
    ltS1rem2b_boxOk 2 ⟨11935, 12191, 1024, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_94 :
    ltS1rem2b_boxOk 2 ⟨12191, 12447, 1024, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_95 :
    ltS1rem2b_boxOk 2 ⟨12447, 12703, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_96 :
    ltS1rem2b_boxOk 2 ⟨12703, 12959, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_97 :
    ltS1rem2b_boxOk 2 ⟨12959, 13215, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_98 :
    ltS1rem2b_boxOk 2 ⟨13215, 13471, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_99 :
    ltS1rem2b_boxOk 2 ⟨13471, 13983, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_100 :
    ltS1rem2b_boxOk 2 ⟨13983, 14495, 1024, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_101 :
    ltS1rem2b_boxOk 2 ⟨14495, 15007, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_102 :
    ltS1rem2b_boxOk 2 ⟨15007, 15519, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_103 :
    ltS1rem2b_boxOk 2 ⟨15519, 16031, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_104 :
    ltS1rem2b_boxOk 2 ⟨16031, 16543, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_105 :
    ltS1rem2b_boxOk 2 ⟨16543, 17055, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_106 :
    ltS1rem2b_boxOk 2 ⟨17055, 17567, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_107 :
    ltS1rem2b_boxOk 2 ⟨17567, 18079, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_108 :
    ltS1rem2b_boxOk 2 ⟨18079, 18591, 1024, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_109 :
    ltS1rem2b_boxOk 2 ⟨18591, 19103, 1024, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_110 :
    ltS1rem2b_boxOk 2 ⟨19103, 19615, 1024, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_111 :
    ltS1rem2b_boxOk 2 ⟨19615, 20127, 1024, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_112 :
    ltS1rem2b_boxOk 2 ⟨20127, 21151, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_113 :
    ltS1rem2b_boxOk 2 ⟨21151, 22175, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_114 :
    ltS1rem2b_boxOk 2 ⟨22175, 23199, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_115 :
    ltS1rem2b_boxOk 2 ⟨23199, 24223, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_116 :
    ltS1rem2b_boxOk 2 ⟨24223, 25247, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_117 :
    ltS1rem2b_boxOk 2 ⟨25247, 26271, 1024, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_118 :
    ltS1rem2b_boxOk 2 ⟨26271, 27295, 1024, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_119 :
    ltS1rem2b_boxOk 2 ⟨27295, 28319, 1024, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_120 :
    ltS1rem2b_boxOk 2 ⟨28319, 29343, 1024, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_121 :
    ltS1rem2b_boxOk 2 ⟨29343, 30367, 1024, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_122 :
    ltS1rem2b_boxOk 2 ⟨30367, 32415, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_123 :
    ltS1rem2b_boxOk 2 ⟨32415, 34463, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_124 :
    ltS1rem2b_boxOk 2 ⟨34463, 36511, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_125 :
    ltS1rem2b_boxOk 2 ⟨36511, 38559, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_126 :
    ltS1rem2b_boxOk 2 ⟨38559, 40607, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_127 :
    ltS1rem2b_boxOk 2 ⟨40607, 42655, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_128 :
    ltS1rem2b_boxOk 2 ⟨42655, 44703, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_129 :
    ltS1rem2b_boxOk 2 ⟨44703, 46751, 1024, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_130 :
    ltS1rem2b_boxOk 2 ⟨46751, 48799, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_131 :
    ltS1rem2b_boxOk 2 ⟨48799, 50847, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_132 :
    ltS1rem2b_boxOk 2 ⟨50847, 54943, 1024, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_133 :
    ltS1rem2b_boxOk 2 ⟨109886, 116383, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_134 :
    ltS1rem2b_boxOk 2 ⟨116383, 122880, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      2 60 1
      6943 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      2 60 1
      3 1 (ltS1rem2b_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_59 <|
  hr
private theorem ltS1rem2b_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      2 60 1
      28319 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      2 60 1
      6943 1024 (ltS1rem2b_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_119 <|
  hr
private theorem ltS1rem2b_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      2 60 1
      28319 1024 ltS1rem2b_sp2_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp2_134 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem2b_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      2 60 1
      3 1 ltS1rem2b_sp2_boxes = true :=
  ltS1rem2b_sp2_ok_s0 <|
  ltS1rem2b_sp2_ok_s1 <|
  ltS1rem2b_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
