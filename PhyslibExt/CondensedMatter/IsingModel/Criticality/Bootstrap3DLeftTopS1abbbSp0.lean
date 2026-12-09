/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbbCore

/-!
# Single Spin Chunk 0 for `[0.5013125, 0.5015] (Δ_ε ≥ 1.0900)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS1abbb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abbb_sp2_0 :
    ltS1abbb_boxOk 2 ⟨6144, 6145, 2048, 19, 12, 2⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_1 :
    ltS1abbb_boxOk 2 ⟨6145, 6147, 2048, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_2 :
    ltS1abbb_boxOk 2 ⟨6147, 6151, 2048, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_3 :
    ltS1abbb_boxOk 2 ⟨6151, 6159, 2048, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_4 :
    ltS1abbb_boxOk 2 ⟨6159, 6175, 2048, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_5 :
    ltS1abbb_boxOk 2 ⟨6175, 6207, 2048, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_6 :
    ltS1abbb_boxOk 2 ⟨6207, 6271, 2048, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_7 :
    ltS1abbb_boxOk 2 ⟨6271, 6399, 2048, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_8 :
    ltS1abbb_boxOk 2 ⟨6399, 6527, 2048, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_9 :
    ltS1abbb_boxOk 2 ⟨6527, 6655, 2048, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_10 :
    ltS1abbb_boxOk 2 ⟨6655, 6783, 2048, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_11 :
    ltS1abbb_boxOk 2 ⟨6783, 6911, 2048, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_12 :
    ltS1abbb_boxOk 2 ⟨6911, 7039, 2048, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_13 :
    ltS1abbb_boxOk 2 ⟨7039, 7167, 2048, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_14 :
    ltS1abbb_boxOk 2 ⟨7167, 7295, 2048, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_15 :
    ltS1abbb_boxOk 2 ⟨7295, 7551, 2048, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_16 :
    ltS1abbb_boxOk 2 ⟨7551, 7807, 2048, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_17 :
    ltS1abbb_boxOk 2 ⟨7807, 8063, 2048, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_18 :
    ltS1abbb_boxOk 2 ⟨8063, 8319, 2048, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_19 :
    ltS1abbb_boxOk 2 ⟨8319, 8575, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_20 :
    ltS1abbb_boxOk 2 ⟨8575, 8831, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_21 :
    ltS1abbb_boxOk 2 ⟨8831, 9087, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_22 :
    ltS1abbb_boxOk 2 ⟨9087, 9343, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_23 :
    ltS1abbb_boxOk 2 ⟨9343, 9599, 2048, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_24 :
    ltS1abbb_boxOk 2 ⟨9599, 9727, 2048, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_25 :
    ltS1abbb_boxOk 2 ⟨9727, 9855, 2048, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_26 :
    ltS1abbb_boxOk 2 ⟨9855, 9983, 2048, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_27 :
    ltS1abbb_boxOk 2 ⟨9983, 10111, 2048, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_28 :
    ltS1abbb_boxOk 2 ⟨10111, 10239, 2048, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_29 :
    ltS1abbb_boxOk 2 ⟨10239, 10367, 2048, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_30 :
    ltS1abbb_boxOk 2 ⟨10367, 10495, 2048, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_31 :
    ltS1abbb_boxOk 2 ⟨10495, 10623, 2048, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_32 :
    ltS1abbb_boxOk 2 ⟨10623, 10751, 2048, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_33 :
    ltS1abbb_boxOk 2 ⟨10751, 10879, 2048, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_34 :
    ltS1abbb_boxOk 2 ⟨10879, 11007, 2048, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_35 :
    ltS1abbb_boxOk 2 ⟨11007, 11135, 2048, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_36 :
    ltS1abbb_boxOk 2 ⟨11135, 11263, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_37 :
    ltS1abbb_boxOk 2 ⟨11263, 11391, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_38 :
    ltS1abbb_boxOk 2 ⟨11391, 11519, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_39 :
    ltS1abbb_boxOk 2 ⟨11519, 11647, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_40 :
    ltS1abbb_boxOk 2 ⟨11647, 11775, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_41 :
    ltS1abbb_boxOk 2 ⟨11775, 11903, 2048, 18, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_42 :
    ltS1abbb_boxOk 2 ⟨11903, 11967, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_43 :
    ltS1abbb_boxOk 2 ⟨11967, 12031, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_44 :
    ltS1abbb_boxOk 2 ⟨12031, 12095, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_45 :
    ltS1abbb_boxOk 2 ⟨12095, 12159, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_46 :
    ltS1abbb_boxOk 2 ⟨12159, 12223, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_47 :
    ltS1abbb_boxOk 2 ⟨12223, 12287, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_48 :
    ltS1abbb_boxOk 2 ⟨12287, 12351, 2048, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_49 :
    ltS1abbb_boxOk 2 ⟨12351, 12415, 2048, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_50 :
    ltS1abbb_boxOk 2 ⟨12415, 12479, 2048, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_51 :
    ltS1abbb_boxOk 2 ⟨12479, 12511, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_52 :
    ltS1abbb_boxOk 2 ⟨12511, 12543, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_53 :
    ltS1abbb_boxOk 2 ⟨12543, 12575, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_54 :
    ltS1abbb_boxOk 2 ⟨12575, 12607, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_55 :
    ltS1abbb_boxOk 2 ⟨12607, 12639, 2048, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_56 :
    ltS1abbb_boxOk 2 ⟨12639, 12671, 2048, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_57 :
    ltS1abbb_boxOk 2 ⟨12671, 12703, 2048, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_58 :
    ltS1abbb_boxOk 2 ⟨12703, 12735, 2048, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_59 :
    ltS1abbb_boxOk 2 ⟨12735, 12767, 2048, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_60 :
    ltS1abbb_boxOk 2 ⟨12767, 12799, 2048, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_61 :
    ltS1abbb_boxOk 2 ⟨12799, 12831, 2048, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_62 :
    ltS1abbb_boxOk 2 ⟨12831, 12863, 2048, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_63 :
    ltS1abbb_boxOk 2 ⟨12863, 12895, 2048, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_64 :
    ltS1abbb_boxOk 2 ⟨12895, 12927, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_65 :
    ltS1abbb_boxOk 2 ⟨12927, 12959, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_66 :
    ltS1abbb_boxOk 2 ⟨12959, 12991, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_67 :
    ltS1abbb_boxOk 2 ⟨12991, 13023, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_68 :
    ltS1abbb_boxOk 2 ⟨13023, 13055, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_69 :
    ltS1abbb_boxOk 2 ⟨13055, 13119, 2048, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_70 :
    ltS1abbb_boxOk 2 ⟨13119, 13183, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_71 :
    ltS1abbb_boxOk 2 ⟨13183, 13247, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_72 :
    ltS1abbb_boxOk 2 ⟨13247, 13311, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_73 :
    ltS1abbb_boxOk 2 ⟨13311, 13375, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_74 :
    ltS1abbb_boxOk 2 ⟨13375, 13439, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_75 :
    ltS1abbb_boxOk 2 ⟨13439, 13503, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_76 :
    ltS1abbb_boxOk 2 ⟨13503, 13567, 2048, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_77 :
    ltS1abbb_boxOk 2 ⟨13567, 13631, 2048, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_78 :
    ltS1abbb_boxOk 2 ⟨13631, 13759, 2048, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_79 :
    ltS1abbb_boxOk 2 ⟨13759, 13887, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_80 :
    ltS1abbb_boxOk 2 ⟨13887, 14015, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_81 :
    ltS1abbb_boxOk 2 ⟨14015, 14143, 2048, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_82 :
    ltS1abbb_boxOk 2 ⟨14143, 14271, 2048, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_83 :
    ltS1abbb_boxOk 2 ⟨14271, 14399, 2048, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_84 :
    ltS1abbb_boxOk 2 ⟨14399, 14527, 2048, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_85 :
    ltS1abbb_boxOk 2 ⟨14527, 14655, 2048, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_86 :
    ltS1abbb_boxOk 2 ⟨14655, 14783, 2048, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_87 :
    ltS1abbb_boxOk 2 ⟨14783, 14911, 2048, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_88 :
    ltS1abbb_boxOk 2 ⟨14911, 15039, 2048, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_89 :
    ltS1abbb_boxOk 2 ⟨15039, 15167, 2048, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_90 :
    ltS1abbb_boxOk 2 ⟨15167, 15295, 2048, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_91 :
    ltS1abbb_boxOk 2 ⟨15295, 15551, 2048, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_92 :
    ltS1abbb_boxOk 2 ⟨15551, 15807, 2048, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_93 :
    ltS1abbb_boxOk 2 ⟨15807, 16063, 2048, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_94 :
    ltS1abbb_boxOk 2 ⟨16063, 16319, 2048, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_95 :
    ltS1abbb_boxOk 2 ⟨16319, 16575, 2048, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_96 :
    ltS1abbb_boxOk 2 ⟨16575, 16831, 2048, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_97 :
    ltS1abbb_boxOk 2 ⟨16831, 17087, 2048, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_98 :
    ltS1abbb_boxOk 2 ⟨17087, 17343, 2048, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_99 :
    ltS1abbb_boxOk 2 ⟨17343, 17599, 2048, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_100 :
    ltS1abbb_boxOk 2 ⟨17599, 17855, 2048, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_101 :
    ltS1abbb_boxOk 2 ⟨17855, 18111, 2048, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_102 :
    ltS1abbb_boxOk 2 ⟨18111, 18367, 2048, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_103 :
    ltS1abbb_boxOk 2 ⟨18367, 18623, 2048, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_104 :
    ltS1abbb_boxOk 2 ⟨18623, 18879, 2048, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_105 :
    ltS1abbb_boxOk 2 ⟨18879, 19135, 2048, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_106 :
    ltS1abbb_boxOk 2 ⟨19135, 19391, 2048, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_107 :
    ltS1abbb_boxOk 2 ⟨19391, 19903, 2048, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_108 :
    ltS1abbb_boxOk 2 ⟨19903, 20415, 2048, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_109 :
    ltS1abbb_boxOk 2 ⟨20415, 20927, 2048, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_110 :
    ltS1abbb_boxOk 2 ⟨20927, 21439, 2048, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_111 :
    ltS1abbb_boxOk 2 ⟨21439, 21951, 2048, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_112 :
    ltS1abbb_boxOk 2 ⟨21951, 22463, 2048, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_113 :
    ltS1abbb_boxOk 2 ⟨22463, 22975, 2048, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_114 :
    ltS1abbb_boxOk 2 ⟨22975, 23487, 2048, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_115 :
    ltS1abbb_boxOk 2 ⟨23487, 23999, 2048, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_116 :
    ltS1abbb_boxOk 2 ⟨23999, 24511, 2048, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_117 :
    ltS1abbb_boxOk 2 ⟨24511, 25023, 2048, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_118 :
    ltS1abbb_boxOk 2 ⟨25023, 25535, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_119 :
    ltS1abbb_boxOk 2 ⟨25535, 26047, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_120 :
    ltS1abbb_boxOk 2 ⟨26047, 26559, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_121 :
    ltS1abbb_boxOk 2 ⟨26559, 27071, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_122 :
    ltS1abbb_boxOk 2 ⟨27071, 27583, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_123 :
    ltS1abbb_boxOk 2 ⟨27583, 28095, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_124 :
    ltS1abbb_boxOk 2 ⟨28095, 29119, 2048, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_125 :
    ltS1abbb_boxOk 2 ⟨29119, 30143, 2048, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_126 :
    ltS1abbb_boxOk 2 ⟨30143, 31167, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_127 :
    ltS1abbb_boxOk 2 ⟨31167, 32191, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_128 :
    ltS1abbb_boxOk 2 ⟨32191, 33215, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_129 :
    ltS1abbb_boxOk 2 ⟨33215, 34239, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_130 :
    ltS1abbb_boxOk 2 ⟨34239, 35263, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_131 :
    ltS1abbb_boxOk 2 ⟨35263, 36287, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_132 :
    ltS1abbb_boxOk 2 ⟨36287, 37311, 2048, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_133 :
    ltS1abbb_boxOk 2 ⟨37311, 38335, 2048, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_134 :
    ltS1abbb_boxOk 2 ⟨38335, 39359, 2048, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_135 :
    ltS1abbb_boxOk 2 ⟨39359, 40383, 2048, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_136 :
    ltS1abbb_boxOk 2 ⟨40383, 42431, 2048, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_137 :
    ltS1abbb_boxOk 2 ⟨42431, 44479, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_138 :
    ltS1abbb_boxOk 2 ⟨44479, 46527, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_139 :
    ltS1abbb_boxOk 2 ⟨46527, 48575, 2048, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_140 :
    ltS1abbb_boxOk 2 ⟨48575, 50623, 2048, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_141 :
    ltS1abbb_boxOk 2 ⟨50623, 52671, 2048, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_142 :
    ltS1abbb_boxOk 2 ⟨52671, 54719, 2048, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_143 :
    ltS1abbb_boxOk 2 ⟨54719, 56767, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_144 :
    ltS1abbb_boxOk 2 ⟨56767, 58815, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_145 :
    ltS1abbb_boxOk 2 ⟨58815, 60863, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_146 :
    ltS1abbb_boxOk 2 ⟨60863, 62911, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_147 :
    ltS1abbb_boxOk 2 ⟨62911, 67007, 2048, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_148 :
    ltS1abbb_boxOk 2 ⟨67007, 71103, 2048, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_149 :
    ltS1abbb_boxOk 2 ⟨71103, 75199, 2048, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_150 :
    ltS1abbb_boxOk 2 ⟨150398, 157119, 4096, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_151 :
    ltS1abbb_boxOk 2 ⟨157119, 163840, 4096, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      2 40 1
      12767 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      2 40 1
      3 1 (ltS1abbb_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_59 <|
  hr
private theorem ltS1abbb_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      2 40 1
      26047 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      2 40 1
      12767 2048 (ltS1abbb_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_119 <|
  hr
private theorem ltS1abbb_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      2 40 1
      26047 2048 ltS1abbb_sp2_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp2_151 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1abbb_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      2 40 1
      3 1 ltS1abbb_sp2_boxes = true :=
  ltS1abbb_sp2_ok_s0 <|
  ltS1abbb_sp2_ok_s1 <|
  ltS1abbb_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
