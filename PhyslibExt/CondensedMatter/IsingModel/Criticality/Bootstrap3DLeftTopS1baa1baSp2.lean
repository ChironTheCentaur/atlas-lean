/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baCore

/-!
# Single Spin Chunk 2 for `[0.50178125, 0.501828125] x [1.09, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS1baa1ba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1baa1ba_sp6_0 :
    ltS1baa1ba_boxOk 6 ⟨3584, 3585, 512, 32, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_1 :
    ltS1baa1ba_boxOk 6 ⟨3585, 3586, 512, 32, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_2 :
    ltS1baa1ba_boxOk 6 ⟨7172, 7173, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_3 :
    ltS1baa1ba_boxOk 6 ⟨7173, 7175, 1024, 32, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_4 :
    ltS1baa1ba_boxOk 6 ⟨7175, 7177, 1024, 32, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_5 :
    ltS1baa1ba_boxOk 6 ⟨7177, 7179, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_6 :
    ltS1baa1ba_boxOk 6 ⟨7179, 7181, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_7 :
    ltS1baa1ba_boxOk 6 ⟨7181, 7183, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_8 :
    ltS1baa1ba_boxOk 6 ⟨7183, 7185, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_9 :
    ltS1baa1ba_boxOk 6 ⟨7185, 7189, 1024, 32, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_10 :
    ltS1baa1ba_boxOk 6 ⟨7189, 7193, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_11 :
    ltS1baa1ba_boxOk 6 ⟨7193, 7197, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_12 :
    ltS1baa1ba_boxOk 6 ⟨7197, 7201, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_13 :
    ltS1baa1ba_boxOk 6 ⟨7201, 7205, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_14 :
    ltS1baa1ba_boxOk 6 ⟨7205, 7209, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_15 :
    ltS1baa1ba_boxOk 6 ⟨7209, 7213, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_16 :
    ltS1baa1ba_boxOk 6 ⟨7213, 7221, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_17 :
    ltS1baa1ba_boxOk 6 ⟨7221, 7229, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_18 :
    ltS1baa1ba_boxOk 6 ⟨7229, 7237, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_19 :
    ltS1baa1ba_boxOk 6 ⟨7237, 7245, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_20 :
    ltS1baa1ba_boxOk 6 ⟨7245, 7253, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_21 :
    ltS1baa1ba_boxOk 6 ⟨7253, 7261, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_22 :
    ltS1baa1ba_boxOk 6 ⟨7261, 7269, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_23 :
    ltS1baa1ba_boxOk 6 ⟨7269, 7277, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_24 :
    ltS1baa1ba_boxOk 6 ⟨7277, 7285, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_25 :
    ltS1baa1ba_boxOk 6 ⟨7285, 7301, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_26 :
    ltS1baa1ba_boxOk 6 ⟨7301, 7317, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_27 :
    ltS1baa1ba_boxOk 6 ⟨7317, 7333, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_28 :
    ltS1baa1ba_boxOk 6 ⟨7333, 7349, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_29 :
    ltS1baa1ba_boxOk 6 ⟨7349, 7365, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_30 :
    ltS1baa1ba_boxOk 6 ⟨7365, 7381, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_31 :
    ltS1baa1ba_boxOk 6 ⟨7381, 7397, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_32 :
    ltS1baa1ba_boxOk 6 ⟨7397, 7413, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_33 :
    ltS1baa1ba_boxOk 6 ⟨7413, 7429, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_34 :
    ltS1baa1ba_boxOk 6 ⟨7429, 7445, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_35 :
    ltS1baa1ba_boxOk 6 ⟨7445, 7461, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_36 :
    ltS1baa1ba_boxOk 6 ⟨7461, 7477, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_37 :
    ltS1baa1ba_boxOk 6 ⟨7477, 7493, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_38 :
    ltS1baa1ba_boxOk 6 ⟨7493, 7509, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_39 :
    ltS1baa1ba_boxOk 6 ⟨7509, 7525, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_40 :
    ltS1baa1ba_boxOk 6 ⟨7525, 7557, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_41 :
    ltS1baa1ba_boxOk 6 ⟨7557, 7589, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_42 :
    ltS1baa1ba_boxOk 6 ⟨7589, 7621, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_43 :
    ltS1baa1ba_boxOk 6 ⟨7621, 7653, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_44 :
    ltS1baa1ba_boxOk 6 ⟨7653, 7685, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_45 :
    ltS1baa1ba_boxOk 6 ⟨7685, 7717, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_46 :
    ltS1baa1ba_boxOk 6 ⟨7717, 7749, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_47 :
    ltS1baa1ba_boxOk 6 ⟨7749, 7781, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_48 :
    ltS1baa1ba_boxOk 6 ⟨7781, 7813, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_49 :
    ltS1baa1ba_boxOk 6 ⟨7813, 7845, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_50 :
    ltS1baa1ba_boxOk 6 ⟨7845, 7877, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_51 :
    ltS1baa1ba_boxOk 6 ⟨7877, 7909, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_52 :
    ltS1baa1ba_boxOk 6 ⟨7909, 7941, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_53 :
    ltS1baa1ba_boxOk 6 ⟨7941, 7973, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_54 :
    ltS1baa1ba_boxOk 6 ⟨7973, 8005, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_55 :
    ltS1baa1ba_boxOk 6 ⟨8005, 8037, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_56 :
    ltS1baa1ba_boxOk 6 ⟨8037, 8069, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_57 :
    ltS1baa1ba_boxOk 6 ⟨8069, 8101, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_58 :
    ltS1baa1ba_boxOk 6 ⟨8101, 8133, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_59 :
    ltS1baa1ba_boxOk 6 ⟨8133, 8165, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_60 :
    ltS1baa1ba_boxOk 6 ⟨8165, 8197, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_61 :
    ltS1baa1ba_boxOk 6 ⟨8197, 8229, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_62 :
    ltS1baa1ba_boxOk 6 ⟨8229, 8261, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_63 :
    ltS1baa1ba_boxOk 6 ⟨8261, 8293, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_64 :
    ltS1baa1ba_boxOk 6 ⟨8293, 8325, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_65 :
    ltS1baa1ba_boxOk 6 ⟨8325, 8357, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_66 :
    ltS1baa1ba_boxOk 6 ⟨8357, 8389, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_67 :
    ltS1baa1ba_boxOk 6 ⟨8389, 8421, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_68 :
    ltS1baa1ba_boxOk 6 ⟨8421, 8453, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_69 :
    ltS1baa1ba_boxOk 6 ⟨8453, 8485, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_70 :
    ltS1baa1ba_boxOk 6 ⟨8485, 8517, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_71 :
    ltS1baa1ba_boxOk 6 ⟨8517, 8549, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_72 :
    ltS1baa1ba_boxOk 6 ⟨8549, 8581, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_73 :
    ltS1baa1ba_boxOk 6 ⟨8581, 8613, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_74 :
    ltS1baa1ba_boxOk 6 ⟨8613, 8645, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_75 :
    ltS1baa1ba_boxOk 6 ⟨8645, 8677, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_76 :
    ltS1baa1ba_boxOk 6 ⟨8677, 8709, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_77 :
    ltS1baa1ba_boxOk 6 ⟨8709, 8741, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_78 :
    ltS1baa1ba_boxOk 6 ⟨8741, 8773, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_79 :
    ltS1baa1ba_boxOk 6 ⟨8773, 8805, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_80 :
    ltS1baa1ba_boxOk 6 ⟨8805, 8837, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_81 :
    ltS1baa1ba_boxOk 6 ⟨8837, 8869, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_82 :
    ltS1baa1ba_boxOk 6 ⟨8869, 8901, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_83 :
    ltS1baa1ba_boxOk 6 ⟨8901, 8933, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_84 :
    ltS1baa1ba_boxOk 6 ⟨8933, 8965, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_85 :
    ltS1baa1ba_boxOk 6 ⟨8965, 8997, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_86 :
    ltS1baa1ba_boxOk 6 ⟨8997, 9029, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_87 :
    ltS1baa1ba_boxOk 6 ⟨9029, 9061, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_88 :
    ltS1baa1ba_boxOk 6 ⟨9061, 9093, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_89 :
    ltS1baa1ba_boxOk 6 ⟨9093, 9125, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_90 :
    ltS1baa1ba_boxOk 6 ⟨9125, 9157, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_91 :
    ltS1baa1ba_boxOk 6 ⟨9157, 9189, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_92 :
    ltS1baa1ba_boxOk 6 ⟨9189, 9221, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_93 :
    ltS1baa1ba_boxOk 6 ⟨9221, 9253, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_94 :
    ltS1baa1ba_boxOk 6 ⟨9253, 9285, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_95 :
    ltS1baa1ba_boxOk 6 ⟨9285, 9317, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_96 :
    ltS1baa1ba_boxOk 6 ⟨9317, 9349, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_97 :
    ltS1baa1ba_boxOk 6 ⟨9349, 9381, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_98 :
    ltS1baa1ba_boxOk 6 ⟨9381, 9413, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_99 :
    ltS1baa1ba_boxOk 6 ⟨9413, 9445, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_100 :
    ltS1baa1ba_boxOk 6 ⟨9445, 9477, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_101 :
    ltS1baa1ba_boxOk 6 ⟨9477, 9509, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_102 :
    ltS1baa1ba_boxOk 6 ⟨9509, 9541, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_103 :
    ltS1baa1ba_boxOk 6 ⟨9541, 9573, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_104 :
    ltS1baa1ba_boxOk 6 ⟨9573, 9605, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_105 :
    ltS1baa1ba_boxOk 6 ⟨9605, 9621, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_106 :
    ltS1baa1ba_boxOk 6 ⟨9621, 9637, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_107 :
    ltS1baa1ba_boxOk 6 ⟨9637, 9653, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_108 :
    ltS1baa1ba_boxOk 6 ⟨9653, 9669, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_109 :
    ltS1baa1ba_boxOk 6 ⟨9669, 9685, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_110 :
    ltS1baa1ba_boxOk 6 ⟨9685, 9701, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_111 :
    ltS1baa1ba_boxOk 6 ⟨9701, 9717, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_112 :
    ltS1baa1ba_boxOk 6 ⟨9717, 9733, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_113 :
    ltS1baa1ba_boxOk 6 ⟨9733, 9749, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_114 :
    ltS1baa1ba_boxOk 6 ⟨9749, 9765, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_115 :
    ltS1baa1ba_boxOk 6 ⟨9765, 9781, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_116 :
    ltS1baa1ba_boxOk 6 ⟨9781, 9797, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_117 :
    ltS1baa1ba_boxOk 6 ⟨9797, 9813, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_118 :
    ltS1baa1ba_boxOk 6 ⟨9813, 9829, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_119 :
    ltS1baa1ba_boxOk 6 ⟨9829, 9845, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_120 :
    ltS1baa1ba_boxOk 6 ⟨9845, 9861, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_121 :
    ltS1baa1ba_boxOk 6 ⟨9861, 9877, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_122 :
    ltS1baa1ba_boxOk 6 ⟨9877, 9893, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_123 :
    ltS1baa1ba_boxOk 6 ⟨9893, 9909, 1024, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_124 :
    ltS1baa1ba_boxOk 6 ⟨9909, 9925, 1024, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_125 :
    ltS1baa1ba_boxOk 6 ⟨9925, 9941, 1024, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_126 :
    ltS1baa1ba_boxOk 6 ⟨9941, 9957, 1024, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_127 :
    ltS1baa1ba_boxOk 6 ⟨9957, 9973, 1024, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_128 :
    ltS1baa1ba_boxOk 6 ⟨9973, 9989, 1024, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_129 :
    ltS1baa1ba_boxOk 6 ⟨9989, 10005, 1024, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_130 :
    ltS1baa1ba_boxOk 6 ⟨10005, 10021, 1024, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_131 :
    ltS1baa1ba_boxOk 6 ⟨10021, 10037, 1024, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_132 :
    ltS1baa1ba_boxOk 6 ⟨10037, 10053, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_133 :
    ltS1baa1ba_boxOk 6 ⟨10053, 10069, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_134 :
    ltS1baa1ba_boxOk 6 ⟨10069, 10085, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_135 :
    ltS1baa1ba_boxOk 6 ⟨10085, 10101, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_136 :
    ltS1baa1ba_boxOk 6 ⟨10101, 10117, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_137 :
    ltS1baa1ba_boxOk 6 ⟨10117, 10133, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_138 :
    ltS1baa1ba_boxOk 6 ⟨10133, 10149, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_139 :
    ltS1baa1ba_boxOk 6 ⟨10149, 10165, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_140 :
    ltS1baa1ba_boxOk 6 ⟨10165, 10181, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_141 :
    ltS1baa1ba_boxOk 6 ⟨10181, 10197, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_142 :
    ltS1baa1ba_boxOk 6 ⟨10197, 10213, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_143 :
    ltS1baa1ba_boxOk 6 ⟨10213, 10229, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_144 :
    ltS1baa1ba_boxOk 6 ⟨10229, 10245, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_145 :
    ltS1baa1ba_boxOk 6 ⟨10245, 10277, 1024, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_146 :
    ltS1baa1ba_boxOk 6 ⟨10277, 10309, 1024, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_147 :
    ltS1baa1ba_boxOk 6 ⟨10309, 10341, 1024, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_148 :
    ltS1baa1ba_boxOk 6 ⟨10341, 10373, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_149 :
    ltS1baa1ba_boxOk 6 ⟨10373, 10405, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_150 :
    ltS1baa1ba_boxOk 6 ⟨10405, 10437, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_151 :
    ltS1baa1ba_boxOk 6 ⟨10437, 10469, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_152 :
    ltS1baa1ba_boxOk 6 ⟨10469, 10501, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_153 :
    ltS1baa1ba_boxOk 6 ⟨10501, 10533, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_154 :
    ltS1baa1ba_boxOk 6 ⟨10533, 10565, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_155 :
    ltS1baa1ba_boxOk 6 ⟨10565, 10597, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_156 :
    ltS1baa1ba_boxOk 6 ⟨10597, 10629, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_157 :
    ltS1baa1ba_boxOk 6 ⟨10629, 10661, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_158 :
    ltS1baa1ba_boxOk 6 ⟨10661, 10693, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_159 :
    ltS1baa1ba_boxOk 6 ⟨10693, 10725, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_160 :
    ltS1baa1ba_boxOk 6 ⟨10725, 10789, 1024, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_161 :
    ltS1baa1ba_boxOk 6 ⟨10789, 10853, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_162 :
    ltS1baa1ba_boxOk 6 ⟨10853, 10917, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_163 :
    ltS1baa1ba_boxOk 6 ⟨10917, 10981, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_164 :
    ltS1baa1ba_boxOk 6 ⟨10981, 11045, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_165 :
    ltS1baa1ba_boxOk 6 ⟨11045, 11109, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_166 :
    ltS1baa1ba_boxOk 6 ⟨11109, 11173, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_167 :
    ltS1baa1ba_boxOk 6 ⟨11173, 11237, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_168 :
    ltS1baa1ba_boxOk 6 ⟨11237, 11301, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_169 :
    ltS1baa1ba_boxOk 6 ⟨11301, 11365, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_170 :
    ltS1baa1ba_boxOk 6 ⟨11365, 11429, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_171 :
    ltS1baa1ba_boxOk 6 ⟨11429, 11493, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_172 :
    ltS1baa1ba_boxOk 6 ⟨11493, 11557, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_173 :
    ltS1baa1ba_boxOk 6 ⟨11557, 11621, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_174 :
    ltS1baa1ba_boxOk 6 ⟨11621, 11685, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_175 :
    ltS1baa1ba_boxOk 6 ⟨11685, 11813, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_176 :
    ltS1baa1ba_boxOk 6 ⟨11813, 11941, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_177 :
    ltS1baa1ba_boxOk 6 ⟨11941, 12069, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_178 :
    ltS1baa1ba_boxOk 6 ⟨12069, 12197, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_179 :
    ltS1baa1ba_boxOk 6 ⟨12197, 12325, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_180 :
    ltS1baa1ba_boxOk 6 ⟨12325, 12453, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_181 :
    ltS1baa1ba_boxOk 6 ⟨12453, 12581, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_182 :
    ltS1baa1ba_boxOk 6 ⟨12581, 12709, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_183 :
    ltS1baa1ba_boxOk 6 ⟨12709, 12837, 1024, 29, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_184 :
    ltS1baa1ba_boxOk 6 ⟨12837, 12965, 1024, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_185 :
    ltS1baa1ba_boxOk 6 ⟨12965, 13093, 1024, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_186 :
    ltS1baa1ba_boxOk 6 ⟨13093, 13221, 1024, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_187 :
    ltS1baa1ba_boxOk 6 ⟨13221, 13349, 1024, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_188 :
    ltS1baa1ba_boxOk 6 ⟨13349, 13477, 1024, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_189 :
    ltS1baa1ba_boxOk 6 ⟨13477, 13605, 1024, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_190 :
    ltS1baa1ba_boxOk 6 ⟨13605, 13861, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_191 :
    ltS1baa1ba_boxOk 6 ⟨13861, 14117, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_192 :
    ltS1baa1ba_boxOk 6 ⟨14117, 14373, 1024, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_193 :
    ltS1baa1ba_boxOk 6 ⟨14373, 14629, 1024, 28, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_194 :
    ltS1baa1ba_boxOk 6 ⟨14629, 14885, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_195 :
    ltS1baa1ba_boxOk 6 ⟨14885, 15141, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_196 :
    ltS1baa1ba_boxOk 6 ⟨15141, 15397, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_197 :
    ltS1baa1ba_boxOk 6 ⟨15397, 15653, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_198 :
    ltS1baa1ba_boxOk 6 ⟨15653, 15909, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_199 :
    ltS1baa1ba_boxOk 6 ⟨15909, 16165, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_200 :
    ltS1baa1ba_boxOk 6 ⟨16165, 16421, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_201 :
    ltS1baa1ba_boxOk 6 ⟨16421, 16677, 1024, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_202 :
    ltS1baa1ba_boxOk 6 ⟨16677, 16933, 1024, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_203 :
    ltS1baa1ba_boxOk 6 ⟨16933, 17445, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_204 :
    ltS1baa1ba_boxOk 6 ⟨17445, 17957, 1024, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_205 :
    ltS1baa1ba_boxOk 6 ⟨17957, 18469, 1024, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_206 :
    ltS1baa1ba_boxOk 6 ⟨18469, 18981, 1024, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_207 :
    ltS1baa1ba_boxOk 6 ⟨18981, 19493, 1024, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_208 :
    ltS1baa1ba_boxOk 6 ⟨19493, 20005, 1024, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_209 :
    ltS1baa1ba_boxOk 6 ⟨20005, 20517, 1024, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_210 :
    ltS1baa1ba_boxOk 6 ⟨20517, 21029, 1024, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_211 :
    ltS1baa1ba_boxOk 6 ⟨21029, 21541, 1024, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_212 :
    ltS1baa1ba_boxOk 6 ⟨21541, 22053, 1024, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_213 :
    ltS1baa1ba_boxOk 6 ⟨22053, 22565, 1024, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_214 :
    ltS1baa1ba_boxOk 6 ⟨22565, 23077, 1024, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_215 :
    ltS1baa1ba_boxOk 6 ⟨23077, 23589, 1024, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_216 :
    ltS1baa1ba_boxOk 6 ⟨23589, 24613, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_217 :
    ltS1baa1ba_boxOk 6 ⟨24613, 25637, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_218 :
    ltS1baa1ba_boxOk 6 ⟨25637, 26661, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_219 :
    ltS1baa1ba_boxOk 6 ⟨26661, 27685, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_220 :
    ltS1baa1ba_boxOk 6 ⟨27685, 28709, 1024, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_221 :
    ltS1baa1ba_boxOk 6 ⟨28709, 29733, 1024, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_222 :
    ltS1baa1ba_boxOk 6 ⟨29733, 30757, 1024, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_223 :
    ltS1baa1ba_boxOk 6 ⟨30757, 31781, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_224 :
    ltS1baa1ba_boxOk 6 ⟨31781, 32805, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_225 :
    ltS1baa1ba_boxOk 6 ⟨32805, 33829, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_226 :
    ltS1baa1ba_boxOk 6 ⟨33829, 34853, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_227 :
    ltS1baa1ba_boxOk 6 ⟨34853, 36901, 1024, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_228 :
    ltS1baa1ba_boxOk 6 ⟨36901, 38949, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_229 :
    ltS1baa1ba_boxOk 6 ⟨38949, 40997, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_230 :
    ltS1baa1ba_boxOk 6 ⟨40997, 43045, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_231 :
    ltS1baa1ba_boxOk 6 ⟨43045, 45093, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_232 :
    ltS1baa1ba_boxOk 6 ⟨45093, 47141, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_233 :
    ltS1baa1ba_boxOk 6 ⟨47141, 49189, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_234 :
    ltS1baa1ba_boxOk 6 ⟨49189, 51237, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_235 :
    ltS1baa1ba_boxOk 6 ⟨51237, 53285, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_236 :
    ltS1baa1ba_boxOk 6 ⟨53285, 55333, 1024, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_237 :
    ltS1baa1ba_boxOk 6 ⟨55333, 57381, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_238 :
    ltS1baa1ba_boxOk 6 ⟨57381, 59429, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_239 :
    ltS1baa1ba_boxOk 6 ⟨59429, 63525, 1024, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_240 :
    ltS1baa1ba_boxOk 6 ⟨127050, 135205, 2048, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_241 :
    ltS1baa1ba_boxOk 6 ⟨135205, 143360, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      6 70 1
      8165 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      6 70 1
      7 1 (ltS1baa1ba_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_59 <|
  hr
private theorem ltS1baa1ba_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      6 70 1
      9845 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      6 70 1
      8165 1024 (ltS1baa1ba_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_119 <|
  hr
private theorem ltS1baa1ba_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      6 70 1
      12325 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      6 70 1
      9845 1024 (ltS1baa1ba_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_179 <|
  hr
private theorem ltS1baa1ba_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      6 70 1
      63525 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      6 70 1
      12325 1024 (ltS1baa1ba_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_239 <|
  hr
private theorem ltS1baa1ba_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      6 70 1
      63525 1024 ltS1baa1ba_sp6_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp6_241 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1baa1ba_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      6 70 1
      7 1 ltS1baa1ba_sp6_boxes = true :=
  ltS1baa1ba_sp6_ok_s0 <|
  ltS1baa1ba_sp6_ok_s1 <|
  ltS1baa1ba_sp6_ok_s2 <|
  ltS1baa1ba_sp6_ok_s3 <|
  ltS1baa1ba_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
