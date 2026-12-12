/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS28Core

/-!
# Single Spin Chunk 1 for `[0.505700, 0.505850] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS28` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS28_sp4_0 :
    ltS28_boxOk 4 ⟨5120, 5121, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_1 :
    ltS28_boxOk 4 ⟨5121, 5122, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_2 :
    ltS28_boxOk 4 ⟨5122, 5123, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_3 :
    ltS28_boxOk 4 ⟨5123, 5124, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_4 :
    ltS28_boxOk 4 ⟨5124, 5125, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_5 :
    ltS28_boxOk 4 ⟨10250, 10251, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_6 :
    ltS28_boxOk 4 ⟨10251, 10252, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_7 :
    ltS28_boxOk 4 ⟨10252, 10253, 2048, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_8 :
    ltS28_boxOk 4 ⟨20506, 20507, 4096, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_9 :
    ltS28_boxOk 4 ⟨20507, 20508, 4096, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_10 :
    ltS28_boxOk 4 ⟨20508, 20509, 4096, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_11 :
    ltS28_boxOk 4 ⟨41018, 41019, 8192, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_12 :
    ltS28_boxOk 4 ⟨41019, 41020, 8192, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_13 :
    ltS28_boxOk 4 ⟨41020, 41021, 8192, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_14 :
    ltS28_boxOk 4 ⟨41021, 41023, 8192, 28, 12, 2⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_15 :
    ltS28_boxOk 4 ⟨41023, 41025, 8192, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_16 :
    ltS28_boxOk 4 ⟨41025, 41029, 8192, 28, 12, 2⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_17 :
    ltS28_boxOk 4 ⟨41029, 41033, 8192, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_18 :
    ltS28_boxOk 4 ⟨41033, 41037, 8192, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_19 :
    ltS28_boxOk 4 ⟨41037, 41045, 8192, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_20 :
    ltS28_boxOk 4 ⟨41045, 41053, 8192, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_21 :
    ltS28_boxOk 4 ⟨41053, 41061, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_22 :
    ltS28_boxOk 4 ⟨41061, 41069, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_23 :
    ltS28_boxOk 4 ⟨41069, 41085, 8192, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_24 :
    ltS28_boxOk 4 ⟨41085, 41101, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_25 :
    ltS28_boxOk 4 ⟨41101, 41117, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_26 :
    ltS28_boxOk 4 ⟨41117, 41133, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_27 :
    ltS28_boxOk 4 ⟨41133, 41149, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_28 :
    ltS28_boxOk 4 ⟨41149, 41181, 8192, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_29 :
    ltS28_boxOk 4 ⟨41181, 41213, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_30 :
    ltS28_boxOk 4 ⟨41213, 41245, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_31 :
    ltS28_boxOk 4 ⟨41245, 41277, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_32 :
    ltS28_boxOk 4 ⟨41277, 41309, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_33 :
    ltS28_boxOk 4 ⟨41309, 41341, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_34 :
    ltS28_boxOk 4 ⟨41341, 41373, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_35 :
    ltS28_boxOk 4 ⟨41373, 41405, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_36 :
    ltS28_boxOk 4 ⟨41405, 41469, 8192, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_37 :
    ltS28_boxOk 4 ⟨41469, 41533, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_38 :
    ltS28_boxOk 4 ⟨41533, 41597, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_39 :
    ltS28_boxOk 4 ⟨41597, 41661, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_40 :
    ltS28_boxOk 4 ⟨41661, 41725, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_41 :
    ltS28_boxOk 4 ⟨41725, 41789, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_42 :
    ltS28_boxOk 4 ⟨41789, 41853, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_43 :
    ltS28_boxOk 4 ⟨41853, 41917, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_44 :
    ltS28_boxOk 4 ⟨41917, 41981, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_45 :
    ltS28_boxOk 4 ⟨41981, 42045, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_46 :
    ltS28_boxOk 4 ⟨42045, 42109, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_47 :
    ltS28_boxOk 4 ⟨42109, 42173, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_48 :
    ltS28_boxOk 4 ⟨42173, 42301, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_49 :
    ltS28_boxOk 4 ⟨42301, 42429, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_50 :
    ltS28_boxOk 4 ⟨42429, 42557, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_51 :
    ltS28_boxOk 4 ⟨42557, 42685, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_52 :
    ltS28_boxOk 4 ⟨42685, 42813, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_53 :
    ltS28_boxOk 4 ⟨42813, 42941, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_54 :
    ltS28_boxOk 4 ⟨42941, 43069, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_55 :
    ltS28_boxOk 4 ⟨43069, 43197, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_56 :
    ltS28_boxOk 4 ⟨43197, 43325, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_57 :
    ltS28_boxOk 4 ⟨43325, 43453, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_58 :
    ltS28_boxOk 4 ⟨43453, 43581, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_59 :
    ltS28_boxOk 4 ⟨43581, 43709, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_60 :
    ltS28_boxOk 4 ⟨43709, 43837, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_61 :
    ltS28_boxOk 4 ⟨43837, 43965, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_62 :
    ltS28_boxOk 4 ⟨43965, 44093, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_63 :
    ltS28_boxOk 4 ⟨44093, 44221, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_64 :
    ltS28_boxOk 4 ⟨44221, 44349, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_65 :
    ltS28_boxOk 4 ⟨44349, 44477, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_66 :
    ltS28_boxOk 4 ⟨44477, 44605, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_67 :
    ltS28_boxOk 4 ⟨44605, 44733, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_68 :
    ltS28_boxOk 4 ⟨44733, 44861, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_69 :
    ltS28_boxOk 4 ⟨44861, 44989, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_70 :
    ltS28_boxOk 4 ⟨44989, 45117, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_71 :
    ltS28_boxOk 4 ⟨45117, 45245, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_72 :
    ltS28_boxOk 4 ⟨45245, 45373, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_73 :
    ltS28_boxOk 4 ⟨45373, 45629, 8192, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_74 :
    ltS28_boxOk 4 ⟨45629, 45885, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_75 :
    ltS28_boxOk 4 ⟨45885, 46141, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_76 :
    ltS28_boxOk 4 ⟨46141, 46397, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_77 :
    ltS28_boxOk 4 ⟨46397, 46653, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_78 :
    ltS28_boxOk 4 ⟨46653, 46909, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_79 :
    ltS28_boxOk 4 ⟨46909, 47165, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_80 :
    ltS28_boxOk 4 ⟨47165, 47421, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_81 :
    ltS28_boxOk 4 ⟨47421, 47677, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_82 :
    ltS28_boxOk 4 ⟨47677, 47933, 8192, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_83 :
    ltS28_boxOk 4 ⟨47933, 48189, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_84 :
    ltS28_boxOk 4 ⟨48189, 48445, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_85 :
    ltS28_boxOk 4 ⟨48445, 48701, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_86 :
    ltS28_boxOk 4 ⟨48701, 48957, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_87 :
    ltS28_boxOk 4 ⟨48957, 49213, 8192, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_88 :
    ltS28_boxOk 4 ⟨49213, 49469, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_89 :
    ltS28_boxOk 4 ⟨49469, 49725, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_90 :
    ltS28_boxOk 4 ⟨49725, 49981, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_91 :
    ltS28_boxOk 4 ⟨49981, 50237, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_92 :
    ltS28_boxOk 4 ⟨50237, 50493, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_93 :
    ltS28_boxOk 4 ⟨50493, 50749, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_94 :
    ltS28_boxOk 4 ⟨50749, 51005, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_95 :
    ltS28_boxOk 4 ⟨51005, 51261, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_96 :
    ltS28_boxOk 4 ⟨51261, 51517, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_97 :
    ltS28_boxOk 4 ⟨51517, 51773, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_98 :
    ltS28_boxOk 4 ⟨51773, 52029, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_99 :
    ltS28_boxOk 4 ⟨52029, 52285, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_100 :
    ltS28_boxOk 4 ⟨52285, 52541, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_101 :
    ltS28_boxOk 4 ⟨52541, 52797, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_102 :
    ltS28_boxOk 4 ⟨52797, 52925, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_103 :
    ltS28_boxOk 4 ⟨52925, 53053, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_104 :
    ltS28_boxOk 4 ⟨53053, 53181, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_105 :
    ltS28_boxOk 4 ⟨53181, 53309, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_106 :
    ltS28_boxOk 4 ⟨53309, 53437, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_107 :
    ltS28_boxOk 4 ⟨53437, 53565, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_108 :
    ltS28_boxOk 4 ⟨53565, 53693, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_109 :
    ltS28_boxOk 4 ⟨53693, 53821, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_110 :
    ltS28_boxOk 4 ⟨53821, 53949, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_111 :
    ltS28_boxOk 4 ⟨53949, 54077, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_112 :
    ltS28_boxOk 4 ⟨54077, 54205, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_113 :
    ltS28_boxOk 4 ⟨54205, 54333, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_114 :
    ltS28_boxOk 4 ⟨54333, 54461, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_115 :
    ltS28_boxOk 4 ⟨54461, 54589, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_116 :
    ltS28_boxOk 4 ⟨54589, 54717, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_117 :
    ltS28_boxOk 4 ⟨54717, 54845, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_118 :
    ltS28_boxOk 4 ⟨54845, 54973, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_119 :
    ltS28_boxOk 4 ⟨54973, 55101, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_120 :
    ltS28_boxOk 4 ⟨55101, 55229, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_121 :
    ltS28_boxOk 4 ⟨55229, 55357, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_122 :
    ltS28_boxOk 4 ⟨55357, 55485, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_123 :
    ltS28_boxOk 4 ⟨55485, 55613, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_124 :
    ltS28_boxOk 4 ⟨55613, 55741, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_125 :
    ltS28_boxOk 4 ⟨55741, 55869, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_126 :
    ltS28_boxOk 4 ⟨55869, 55997, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_127 :
    ltS28_boxOk 4 ⟨55997, 56125, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_128 :
    ltS28_boxOk 4 ⟨56125, 56253, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_129 :
    ltS28_boxOk 4 ⟨56253, 56381, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_130 :
    ltS28_boxOk 4 ⟨56381, 56509, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_131 :
    ltS28_boxOk 4 ⟨56509, 56637, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_132 :
    ltS28_boxOk 4 ⟨56637, 56765, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_133 :
    ltS28_boxOk 4 ⟨56765, 56893, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_134 :
    ltS28_boxOk 4 ⟨56893, 57021, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_135 :
    ltS28_boxOk 4 ⟨57021, 57149, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_136 :
    ltS28_boxOk 4 ⟨57149, 57277, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_137 :
    ltS28_boxOk 4 ⟨57277, 57405, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_138 :
    ltS28_boxOk 4 ⟨57405, 57533, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_139 :
    ltS28_boxOk 4 ⟨57533, 57661, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_140 :
    ltS28_boxOk 4 ⟨57661, 57789, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_141 :
    ltS28_boxOk 4 ⟨57789, 57917, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_142 :
    ltS28_boxOk 4 ⟨57917, 58045, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_143 :
    ltS28_boxOk 4 ⟨58045, 58173, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_144 :
    ltS28_boxOk 4 ⟨58173, 58237, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_145 :
    ltS28_boxOk 4 ⟨58237, 58301, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_146 :
    ltS28_boxOk 4 ⟨58301, 58365, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_147 :
    ltS28_boxOk 4 ⟨58365, 58429, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_148 :
    ltS28_boxOk 4 ⟨58429, 58493, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_149 :
    ltS28_boxOk 4 ⟨58493, 58557, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_150 :
    ltS28_boxOk 4 ⟨58557, 58621, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_151 :
    ltS28_boxOk 4 ⟨58621, 58685, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_152 :
    ltS28_boxOk 4 ⟨58685, 58749, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_153 :
    ltS28_boxOk 4 ⟨58749, 58813, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_154 :
    ltS28_boxOk 4 ⟨58813, 58877, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_155 :
    ltS28_boxOk 4 ⟨58877, 58941, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_156 :
    ltS28_boxOk 4 ⟨58941, 59005, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_157 :
    ltS28_boxOk 4 ⟨59005, 59069, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_158 :
    ltS28_boxOk 4 ⟨59069, 59133, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_159 :
    ltS28_boxOk 4 ⟨59133, 59197, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_160 :
    ltS28_boxOk 4 ⟨59197, 59261, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_161 :
    ltS28_boxOk 4 ⟨59261, 59325, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_162 :
    ltS28_boxOk 4 ⟨59325, 59389, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_163 :
    ltS28_boxOk 4 ⟨59389, 59453, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_164 :
    ltS28_boxOk 4 ⟨59453, 59517, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_165 :
    ltS28_boxOk 4 ⟨59517, 59581, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_166 :
    ltS28_boxOk 4 ⟨59581, 59645, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_167 :
    ltS28_boxOk 4 ⟨59645, 59709, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_168 :
    ltS28_boxOk 4 ⟨59709, 59773, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_169 :
    ltS28_boxOk 4 ⟨59773, 59805, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_170 :
    ltS28_boxOk 4 ⟨59805, 59837, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_171 :
    ltS28_boxOk 4 ⟨59837, 59869, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_172 :
    ltS28_boxOk 4 ⟨59869, 59901, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_173 :
    ltS28_boxOk 4 ⟨59901, 59933, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_174 :
    ltS28_boxOk 4 ⟨59933, 59965, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_175 :
    ltS28_boxOk 4 ⟨59965, 59997, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_176 :
    ltS28_boxOk 4 ⟨59997, 60029, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_177 :
    ltS28_boxOk 4 ⟨60029, 60061, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_178 :
    ltS28_boxOk 4 ⟨60061, 60093, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_179 :
    ltS28_boxOk 4 ⟨60093, 60125, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_180 :
    ltS28_boxOk 4 ⟨60125, 60157, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_181 :
    ltS28_boxOk 4 ⟨60157, 60189, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_182 :
    ltS28_boxOk 4 ⟨60189, 60221, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_183 :
    ltS28_boxOk 4 ⟨60221, 60253, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_184 :
    ltS28_boxOk 4 ⟨60253, 60285, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_185 :
    ltS28_boxOk 4 ⟨60285, 60317, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_186 :
    ltS28_boxOk 4 ⟨60317, 60349, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_187 :
    ltS28_boxOk 4 ⟨60349, 60381, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_188 :
    ltS28_boxOk 4 ⟨60381, 60413, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_189 :
    ltS28_boxOk 4 ⟨60413, 60445, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_190 :
    ltS28_boxOk 4 ⟨60445, 60477, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_191 :
    ltS28_boxOk 4 ⟨60477, 60509, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_192 :
    ltS28_boxOk 4 ⟨60509, 60541, 8192, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_193 :
    ltS28_boxOk 4 ⟨60541, 60573, 8192, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_194 :
    ltS28_boxOk 4 ⟨60573, 60589, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_195 :
    ltS28_boxOk 4 ⟨60589, 60605, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_196 :
    ltS28_boxOk 4 ⟨60605, 60621, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_197 :
    ltS28_boxOk 4 ⟨60621, 60637, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_198 :
    ltS28_boxOk 4 ⟨60637, 60653, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_199 :
    ltS28_boxOk 4 ⟨60653, 60669, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_200 :
    ltS28_boxOk 4 ⟨60669, 60685, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_201 :
    ltS28_boxOk 4 ⟨60685, 60701, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_202 :
    ltS28_boxOk 4 ⟨60701, 60717, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_203 :
    ltS28_boxOk 4 ⟨60717, 60733, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_204 :
    ltS28_boxOk 4 ⟨60733, 60765, 8192, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_205 :
    ltS28_boxOk 4 ⟨60765, 60797, 8192, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_206 :
    ltS28_boxOk 4 ⟨60797, 60829, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_207 :
    ltS28_boxOk 4 ⟨60829, 60861, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_208 :
    ltS28_boxOk 4 ⟨60861, 60893, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_209 :
    ltS28_boxOk 4 ⟨60893, 60925, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_210 :
    ltS28_boxOk 4 ⟨60925, 60957, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_211 :
    ltS28_boxOk 4 ⟨60957, 60989, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_212 :
    ltS28_boxOk 4 ⟨60989, 61021, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_213 :
    ltS28_boxOk 4 ⟨61021, 61053, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_214 :
    ltS28_boxOk 4 ⟨61053, 61085, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_215 :
    ltS28_boxOk 4 ⟨61085, 61117, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_216 :
    ltS28_boxOk 4 ⟨61117, 61149, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_217 :
    ltS28_boxOk 4 ⟨61149, 61181, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_218 :
    ltS28_boxOk 4 ⟨61181, 61213, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_219 :
    ltS28_boxOk 4 ⟨61213, 61245, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_220 :
    ltS28_boxOk 4 ⟨61245, 61277, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_221 :
    ltS28_boxOk 4 ⟨61277, 61309, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_222 :
    ltS28_boxOk 4 ⟨61309, 61341, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_223 :
    ltS28_boxOk 4 ⟨61341, 61373, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_224 :
    ltS28_boxOk 4 ⟨61373, 61405, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_225 :
    ltS28_boxOk 4 ⟨61405, 61437, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_226 :
    ltS28_boxOk 4 ⟨61437, 61469, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_227 :
    ltS28_boxOk 4 ⟨61469, 61501, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_228 :
    ltS28_boxOk 4 ⟨61501, 61565, 8192, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_229 :
    ltS28_boxOk 4 ⟨61565, 61629, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_230 :
    ltS28_boxOk 4 ⟨61629, 61693, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_231 :
    ltS28_boxOk 4 ⟨61693, 61757, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_232 :
    ltS28_boxOk 4 ⟨61757, 61821, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_233 :
    ltS28_boxOk 4 ⟨61821, 61885, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_234 :
    ltS28_boxOk 4 ⟨61885, 61949, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_235 :
    ltS28_boxOk 4 ⟨61949, 62013, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_236 :
    ltS28_boxOk 4 ⟨62013, 62077, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_237 :
    ltS28_boxOk 4 ⟨62077, 62141, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_238 :
    ltS28_boxOk 4 ⟨62141, 62205, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_239 :
    ltS28_boxOk 4 ⟨62205, 62269, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_240 :
    ltS28_boxOk 4 ⟨62269, 62333, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_241 :
    ltS28_boxOk 4 ⟨62333, 62397, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_242 :
    ltS28_boxOk 4 ⟨62397, 62461, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_243 :
    ltS28_boxOk 4 ⟨62461, 62525, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_244 :
    ltS28_boxOk 4 ⟨62525, 62589, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_245 :
    ltS28_boxOk 4 ⟨62589, 62653, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_246 :
    ltS28_boxOk 4 ⟨62653, 62717, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_247 :
    ltS28_boxOk 4 ⟨62717, 62781, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_248 :
    ltS28_boxOk 4 ⟨62781, 62845, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_249 :
    ltS28_boxOk 4 ⟨62845, 62909, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_250 :
    ltS28_boxOk 4 ⟨62909, 62973, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_251 :
    ltS28_boxOk 4 ⟨62973, 63037, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_252 :
    ltS28_boxOk 4 ⟨63037, 63101, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_253 :
    ltS28_boxOk 4 ⟨63101, 63165, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_254 :
    ltS28_boxOk 4 ⟨63165, 63229, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_255 :
    ltS28_boxOk 4 ⟨63229, 63357, 8192, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_256 :
    ltS28_boxOk 4 ⟨63357, 63485, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_257 :
    ltS28_boxOk 4 ⟨63485, 63613, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_258 :
    ltS28_boxOk 4 ⟨63613, 63741, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_259 :
    ltS28_boxOk 4 ⟨63741, 63869, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_260 :
    ltS28_boxOk 4 ⟨63869, 63997, 8192, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_261 :
    ltS28_boxOk 4 ⟨63997, 64125, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_262 :
    ltS28_boxOk 4 ⟨64125, 64253, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_263 :
    ltS28_boxOk 4 ⟨64253, 64381, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_264 :
    ltS28_boxOk 4 ⟨64381, 64509, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_265 :
    ltS28_boxOk 4 ⟨64509, 64637, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_266 :
    ltS28_boxOk 4 ⟨64637, 64765, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_267 :
    ltS28_boxOk 4 ⟨64765, 64893, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_268 :
    ltS28_boxOk 4 ⟨64893, 65021, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_269 :
    ltS28_boxOk 4 ⟨65021, 65149, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_270 :
    ltS28_boxOk 4 ⟨65149, 65277, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_271 :
    ltS28_boxOk 4 ⟨65277, 65405, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_272 :
    ltS28_boxOk 4 ⟨65405, 65533, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_273 :
    ltS28_boxOk 4 ⟨65533, 65661, 8192, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_274 :
    ltS28_boxOk 4 ⟨65661, 65789, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_275 :
    ltS28_boxOk 4 ⟨65789, 65917, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_276 :
    ltS28_boxOk 4 ⟨65917, 66045, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_277 :
    ltS28_boxOk 4 ⟨66045, 66173, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_278 :
    ltS28_boxOk 4 ⟨66173, 66301, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_279 :
    ltS28_boxOk 4 ⟨66301, 66429, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_280 :
    ltS28_boxOk 4 ⟨66429, 66557, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_281 :
    ltS28_boxOk 4 ⟨66557, 66685, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_282 :
    ltS28_boxOk 4 ⟨66685, 66813, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_283 :
    ltS28_boxOk 4 ⟨66813, 66941, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_284 :
    ltS28_boxOk 4 ⟨66941, 67069, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_285 :
    ltS28_boxOk 4 ⟨67069, 67197, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_286 :
    ltS28_boxOk 4 ⟨67197, 67325, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_287 :
    ltS28_boxOk 4 ⟨67325, 67453, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_288 :
    ltS28_boxOk 4 ⟨67453, 67581, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_289 :
    ltS28_boxOk 4 ⟨67581, 67709, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_290 :
    ltS28_boxOk 4 ⟨67709, 67837, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_291 :
    ltS28_boxOk 4 ⟨67837, 67965, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_292 :
    ltS28_boxOk 4 ⟨67965, 68093, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_293 :
    ltS28_boxOk 4 ⟨68093, 68221, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_294 :
    ltS28_boxOk 4 ⟨68221, 68349, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_295 :
    ltS28_boxOk 4 ⟨68349, 68477, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_296 :
    ltS28_boxOk 4 ⟨68477, 68605, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_297 :
    ltS28_boxOk 4 ⟨68605, 68733, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_298 :
    ltS28_boxOk 4 ⟨68733, 68861, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_299 :
    ltS28_boxOk 4 ⟨68861, 68989, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_300 :
    ltS28_boxOk 4 ⟨68989, 69245, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_301 :
    ltS28_boxOk 4 ⟨69245, 69501, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_302 :
    ltS28_boxOk 4 ⟨69501, 69757, 8192, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_303 :
    ltS28_boxOk 4 ⟨69757, 70013, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_304 :
    ltS28_boxOk 4 ⟨70013, 70269, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_305 :
    ltS28_boxOk 4 ⟨70269, 70525, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_306 :
    ltS28_boxOk 4 ⟨70525, 70781, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_307 :
    ltS28_boxOk 4 ⟨70781, 71037, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_308 :
    ltS28_boxOk 4 ⟨71037, 71293, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_309 :
    ltS28_boxOk 4 ⟨71293, 71549, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_310 :
    ltS28_boxOk 4 ⟨71549, 71805, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_311 :
    ltS28_boxOk 4 ⟨71805, 72061, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_312 :
    ltS28_boxOk 4 ⟨72061, 72317, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_313 :
    ltS28_boxOk 4 ⟨72317, 72573, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_314 :
    ltS28_boxOk 4 ⟨72573, 72829, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_315 :
    ltS28_boxOk 4 ⟨72829, 73085, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_316 :
    ltS28_boxOk 4 ⟨73085, 73341, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_317 :
    ltS28_boxOk 4 ⟨73341, 73597, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_318 :
    ltS28_boxOk 4 ⟨73597, 73853, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_319 :
    ltS28_boxOk 4 ⟨73853, 74109, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_320 :
    ltS28_boxOk 4 ⟨74109, 74365, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_321 :
    ltS28_boxOk 4 ⟨74365, 74621, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_322 :
    ltS28_boxOk 4 ⟨74621, 74877, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_323 :
    ltS28_boxOk 4 ⟨74877, 75133, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_324 :
    ltS28_boxOk 4 ⟨75133, 75389, 8192, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_325 :
    ltS28_boxOk 4 ⟨75389, 75645, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_326 :
    ltS28_boxOk 4 ⟨75645, 75901, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_327 :
    ltS28_boxOk 4 ⟨75901, 76157, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_328 :
    ltS28_boxOk 4 ⟨76157, 76413, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_329 :
    ltS28_boxOk 4 ⟨76413, 76669, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_330 :
    ltS28_boxOk 4 ⟨76669, 76925, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_331 :
    ltS28_boxOk 4 ⟨76925, 77181, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_332 :
    ltS28_boxOk 4 ⟨77181, 77437, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_333 :
    ltS28_boxOk 4 ⟨77437, 77693, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_334 :
    ltS28_boxOk 4 ⟨77693, 77949, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_335 :
    ltS28_boxOk 4 ⟨77949, 78205, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_336 :
    ltS28_boxOk 4 ⟨78205, 78461, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_337 :
    ltS28_boxOk 4 ⟨78461, 78717, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_338 :
    ltS28_boxOk 4 ⟨78717, 78973, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_339 :
    ltS28_boxOk 4 ⟨78973, 79229, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_340 :
    ltS28_boxOk 4 ⟨79229, 79485, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_341 :
    ltS28_boxOk 4 ⟨79485, 79741, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_342 :
    ltS28_boxOk 4 ⟨79741, 79997, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_343 :
    ltS28_boxOk 4 ⟨79997, 80253, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_344 :
    ltS28_boxOk 4 ⟨80253, 80509, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_345 :
    ltS28_boxOk 4 ⟨80509, 80765, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_346 :
    ltS28_boxOk 4 ⟨80765, 81021, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_347 :
    ltS28_boxOk 4 ⟨81021, 81277, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_348 :
    ltS28_boxOk 4 ⟨81277, 81533, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_349 :
    ltS28_boxOk 4 ⟨81533, 81789, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_350 :
    ltS28_boxOk 4 ⟨81789, 82045, 8192, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_351 :
    ltS28_boxOk 4 ⟨82045, 82301, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_352 :
    ltS28_boxOk 4 ⟨82301, 82557, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_353 :
    ltS28_boxOk 4 ⟨82557, 82813, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_354 :
    ltS28_boxOk 4 ⟨82813, 83069, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_355 :
    ltS28_boxOk 4 ⟨83069, 83325, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_356 :
    ltS28_boxOk 4 ⟨83325, 83581, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_357 :
    ltS28_boxOk 4 ⟨83581, 83837, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_358 :
    ltS28_boxOk 4 ⟨83837, 84093, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_359 :
    ltS28_boxOk 4 ⟨84093, 84349, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_360 :
    ltS28_boxOk 4 ⟨84349, 84605, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_361 :
    ltS28_boxOk 4 ⟨84605, 84861, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_362 :
    ltS28_boxOk 4 ⟨84861, 85117, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_363 :
    ltS28_boxOk 4 ⟨85117, 85373, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_364 :
    ltS28_boxOk 4 ⟨85373, 85629, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_365 :
    ltS28_boxOk 4 ⟨85629, 85885, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_366 :
    ltS28_boxOk 4 ⟨85885, 86141, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_367 :
    ltS28_boxOk 4 ⟨86141, 86397, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_368 :
    ltS28_boxOk 4 ⟨86397, 86653, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_369 :
    ltS28_boxOk 4 ⟨86653, 86909, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_370 :
    ltS28_boxOk 4 ⟨86909, 87165, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_371 :
    ltS28_boxOk 4 ⟨87165, 87421, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_372 :
    ltS28_boxOk 4 ⟨87421, 87677, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_373 :
    ltS28_boxOk 4 ⟨87677, 87933, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_374 :
    ltS28_boxOk 4 ⟨87933, 88189, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_375 :
    ltS28_boxOk 4 ⟨88189, 88445, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_376 :
    ltS28_boxOk 4 ⟨88445, 88701, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_377 :
    ltS28_boxOk 4 ⟨88701, 88957, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_378 :
    ltS28_boxOk 4 ⟨88957, 89213, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_379 :
    ltS28_boxOk 4 ⟨89213, 89469, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_380 :
    ltS28_boxOk 4 ⟨89469, 89725, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_381 :
    ltS28_boxOk 4 ⟨89725, 89981, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_382 :
    ltS28_boxOk 4 ⟨89981, 90237, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_383 :
    ltS28_boxOk 4 ⟨90237, 90493, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_384 :
    ltS28_boxOk 4 ⟨90493, 90749, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_385 :
    ltS28_boxOk 4 ⟨90749, 91005, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_386 :
    ltS28_boxOk 4 ⟨91005, 91261, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_387 :
    ltS28_boxOk 4 ⟨91261, 91517, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_388 :
    ltS28_boxOk 4 ⟨91517, 91773, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_389 :
    ltS28_boxOk 4 ⟨91773, 92029, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_390 :
    ltS28_boxOk 4 ⟨92029, 92285, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_391 :
    ltS28_boxOk 4 ⟨92285, 92541, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_392 :
    ltS28_boxOk 4 ⟨92541, 92797, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_393 :
    ltS28_boxOk 4 ⟨92797, 93053, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_394 :
    ltS28_boxOk 4 ⟨93053, 93309, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_395 :
    ltS28_boxOk 4 ⟨93309, 93565, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_396 :
    ltS28_boxOk 4 ⟨93565, 93821, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_397 :
    ltS28_boxOk 4 ⟨93821, 94077, 8192, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_398 :
    ltS28_boxOk 4 ⟨94077, 94333, 8192, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_399 :
    ltS28_boxOk 4 ⟨94333, 94589, 8192, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_400 :
    ltS28_boxOk 4 ⟨94589, 95101, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_401 :
    ltS28_boxOk 4 ⟨95101, 95613, 8192, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_402 :
    ltS28_boxOk 4 ⟨95613, 96125, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_403 :
    ltS28_boxOk 4 ⟨96125, 96637, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_404 :
    ltS28_boxOk 4 ⟨96637, 97149, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_405 :
    ltS28_boxOk 4 ⟨97149, 97661, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_406 :
    ltS28_boxOk 4 ⟨97661, 98173, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_407 :
    ltS28_boxOk 4 ⟨98173, 98685, 8192, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_408 :
    ltS28_boxOk 4 ⟨98685, 99197, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_409 :
    ltS28_boxOk 4 ⟨99197, 99709, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_410 :
    ltS28_boxOk 4 ⟨99709, 100221, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_411 :
    ltS28_boxOk 4 ⟨100221, 100733, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_412 :
    ltS28_boxOk 4 ⟨100733, 101245, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_413 :
    ltS28_boxOk 4 ⟨101245, 101757, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_414 :
    ltS28_boxOk 4 ⟨101757, 102269, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_415 :
    ltS28_boxOk 4 ⟨102269, 102781, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_416 :
    ltS28_boxOk 4 ⟨102781, 103293, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_417 :
    ltS28_boxOk 4 ⟨103293, 103805, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_418 :
    ltS28_boxOk 4 ⟨103805, 104317, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_419 :
    ltS28_boxOk 4 ⟨104317, 104829, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_420 :
    ltS28_boxOk 4 ⟨104829, 105341, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_421 :
    ltS28_boxOk 4 ⟨105341, 105853, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_422 :
    ltS28_boxOk 4 ⟨105853, 106365, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_423 :
    ltS28_boxOk 4 ⟨106365, 106877, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_424 :
    ltS28_boxOk 4 ⟨106877, 107389, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_425 :
    ltS28_boxOk 4 ⟨107389, 107901, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_426 :
    ltS28_boxOk 4 ⟨107901, 108413, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_427 :
    ltS28_boxOk 4 ⟨108413, 108925, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_428 :
    ltS28_boxOk 4 ⟨108925, 109437, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_429 :
    ltS28_boxOk 4 ⟨109437, 109949, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_430 :
    ltS28_boxOk 4 ⟨109949, 110973, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_431 :
    ltS28_boxOk 4 ⟨110973, 111997, 8192, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_432 :
    ltS28_boxOk 4 ⟨111997, 113021, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_433 :
    ltS28_boxOk 4 ⟨113021, 114045, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_434 :
    ltS28_boxOk 4 ⟨114045, 115069, 8192, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_435 :
    ltS28_boxOk 4 ⟨115069, 116093, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_436 :
    ltS28_boxOk 4 ⟨116093, 117117, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_437 :
    ltS28_boxOk 4 ⟨117117, 118141, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_438 :
    ltS28_boxOk 4 ⟨118141, 119165, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_439 :
    ltS28_boxOk 4 ⟨119165, 120189, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_440 :
    ltS28_boxOk 4 ⟨120189, 121213, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_441 :
    ltS28_boxOk 4 ⟨121213, 122237, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_442 :
    ltS28_boxOk 4 ⟨122237, 123261, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_443 :
    ltS28_boxOk 4 ⟨123261, 124285, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_444 :
    ltS28_boxOk 4 ⟨124285, 125309, 8192, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_445 :
    ltS28_boxOk 4 ⟨125309, 126333, 8192, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_446 :
    ltS28_boxOk 4 ⟨126333, 127357, 8192, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_447 :
    ltS28_boxOk 4 ⟨127357, 128381, 8192, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_448 :
    ltS28_boxOk 4 ⟨128381, 129405, 8192, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_449 :
    ltS28_boxOk 4 ⟨129405, 130429, 8192, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_450 :
    ltS28_boxOk 4 ⟨130429, 131453, 8192, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_451 :
    ltS28_boxOk 4 ⟨131453, 132477, 8192, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_452 :
    ltS28_boxOk 4 ⟨132477, 133501, 8192, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_453 :
    ltS28_boxOk 4 ⟨133501, 134525, 8192, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_454 :
    ltS28_boxOk 4 ⟨134525, 135549, 8192, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_455 :
    ltS28_boxOk 4 ⟨135549, 137597, 8192, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_456 :
    ltS28_boxOk 4 ⟨137597, 139645, 8192, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_457 :
    ltS28_boxOk 4 ⟨139645, 141693, 8192, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_458 :
    ltS28_boxOk 4 ⟨141693, 143741, 8192, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_459 :
    ltS28_boxOk 4 ⟨143741, 145789, 8192, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_460 :
    ltS28_boxOk 4 ⟨145789, 147837, 8192, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_461 :
    ltS28_boxOk 4 ⟨147837, 149885, 8192, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_462 :
    ltS28_boxOk 4 ⟨149885, 151933, 8192, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_463 :
    ltS28_boxOk 4 ⟨151933, 153981, 8192, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_464 :
    ltS28_boxOk 4 ⟨153981, 156029, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_465 :
    ltS28_boxOk 4 ⟨156029, 158077, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_466 :
    ltS28_boxOk 4 ⟨158077, 160125, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_467 :
    ltS28_boxOk 4 ⟨160125, 162173, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_468 :
    ltS28_boxOk 4 ⟨162173, 164221, 8192, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_469 :
    ltS28_boxOk 4 ⟨164221, 166269, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_470 :
    ltS28_boxOk 4 ⟨166269, 168317, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_471 :
    ltS28_boxOk 4 ⟨168317, 170365, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_472 :
    ltS28_boxOk 4 ⟨170365, 172413, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_473 :
    ltS28_boxOk 4 ⟨172413, 174461, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_474 :
    ltS28_boxOk 4 ⟨174461, 176509, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_475 :
    ltS28_boxOk 4 ⟨176509, 178557, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_476 :
    ltS28_boxOk 4 ⟨178557, 180605, 8192, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_477 :
    ltS28_boxOk 4 ⟨180605, 184701, 8192, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_478 :
    ltS28_boxOk 4 ⟨184701, 188797, 8192, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_479 :
    ltS28_boxOk 4 ⟨188797, 192893, 8192, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_480 :
    ltS28_boxOk 4 ⟨192893, 196989, 8192, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_481 :
    ltS28_boxOk 4 ⟨196989, 201085, 8192, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_482 :
    ltS28_boxOk 4 ⟨201085, 205181, 8192, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_483 :
    ltS28_boxOk 4 ⟨205181, 209277, 8192, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_484 :
    ltS28_boxOk 4 ⟨209277, 213373, 8192, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_485 :
    ltS28_boxOk 4 ⟨213373, 217469, 8192, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_486 :
    ltS28_boxOk 4 ⟨217469, 221565, 8192, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_487 :
    ltS28_boxOk 4 ⟨221565, 225661, 8192, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_488 :
    ltS28_boxOk 4 ⟨225661, 229757, 8192, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_489 :
    ltS28_boxOk 4 ⟨229757, 233853, 8192, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_490 :
    ltS28_boxOk 4 ⟨233853, 237949, 8192, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_491 :
    ltS28_boxOk 4 ⟨237949, 242045, 8192, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_492 :
    ltS28_boxOk 4 ⟨242045, 246141, 8192, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_493 :
    ltS28_boxOk 4 ⟨246141, 250237, 8192, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_494 :
    ltS28_boxOk 4 ⟨250237, 254333, 8192, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_495 :
    ltS28_boxOk 4 ⟨254333, 258429, 8192, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_496 :
    ltS28_boxOk 4 ⟨258429, 262525, 8192, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_497 :
    ltS28_boxOk 4 ⟨262525, 266621, 8192, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_498 :
    ltS28_boxOk 4 ⟨266621, 270717, 8192, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_499 :
    ltS28_boxOk 4 ⟨270717, 278909, 8192, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_500 :
    ltS28_boxOk 4 ⟨278909, 287101, 8192, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_501 :
    ltS28_boxOk 4 ⟨287101, 295293, 8192, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_502 :
    ltS28_boxOk 4 ⟨295293, 303485, 8192, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_503 :
    ltS28_boxOk 4 ⟨303485, 311677, 8192, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_504 :
    ltS28_boxOk 4 ⟨311677, 319869, 8192, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_505 :
    ltS28_boxOk 4 ⟨319869, 328061, 8192, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_506 :
    ltS28_boxOk 4 ⟨328061, 336253, 8192, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_507 :
    ltS28_boxOk 4 ⟨336253, 344445, 8192, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_508 :
    ltS28_boxOk 4 ⟨344445, 352637, 8192, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_509 :
    ltS28_boxOk 4 ⟨352637, 360829, 8192, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_510 :
    ltS28_boxOk 4 ⟨360829, 369021, 8192, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_511 :
    ltS28_boxOk 4 ⟨369021, 377213, 8192, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_512 :
    ltS28_boxOk 4 ⟨377213, 385405, 8192, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_513 :
    ltS28_boxOk 4 ⟨385405, 393597, 8192, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_514 :
    ltS28_boxOk 4 ⟨393597, 401789, 8192, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_515 :
    ltS28_boxOk 4 ⟨401789, 409981, 8192, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_516 :
    ltS28_boxOk 4 ⟨409981, 418173, 8192, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_517 :
    ltS28_boxOk 4 ⟨418173, 426365, 8192, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_518 :
    ltS28_boxOk 4 ⟨426365, 434557, 8192, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_519 :
    ltS28_boxOk 4 ⟨434557, 442749, 8192, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_520 :
    ltS28_boxOk 4 ⟨442749, 459133, 8192, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_521 :
    ltS28_boxOk 4 ⟨918266, 950653, 16384, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_522 :
    ltS28_boxOk 4 ⟨950653, 983040, 16384, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      43709 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      5 1 (ltS28_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_59 <|
  hr
private theorem ltS28_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      55101 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      43709 8192 (ltS28_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_119 <|
  hr
private theorem ltS28_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      60125 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      55101 8192 (ltS28_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_179 <|
  hr
private theorem ltS28_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      62269 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      60125 8192 (ltS28_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_239 <|
  hr
private theorem ltS28_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      68989 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      62269 8192 (ltS28_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_299 <|
  hr
private theorem ltS28_sp4_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      84349 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      68989 8192 (ltS28_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_359 <|
  hr
private theorem ltS28_sp4_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      104829 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      84349 8192 (ltS28_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_419 <|
  hr
private theorem ltS28_sp4_ok_s7 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      192893 8192 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      104829 8192 (ltS28_sp4_boxes_c7 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_463 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_464 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_465 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_466 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_467 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_468 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_469 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_470 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_471 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_472 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_473 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_474 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_475 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_476 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_477 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_478 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_479 <|
  hr
private theorem ltS28_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      192893 8192 ltS28_sp4_boxes_c8 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_480 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_481 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_482 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_483 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_484 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_485 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_486 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_487 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_488 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_489 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_490 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_491 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_492 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_493 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_494 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_495 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_496 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_497 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_498 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_499 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_500 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_501 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_502 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_503 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_504 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_505 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_506 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_507 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_508 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_509 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_510 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_511 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_512 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_513 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_514 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_515 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_516 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_517 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_518 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_519 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_520 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_521 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp4_522 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS28_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      4 60 1
      5 1 ltS28_sp4_boxes = true :=
  ltS28_sp4_ok_s0 <|
  ltS28_sp4_ok_s1 <|
  ltS28_sp4_ok_s2 <|
  ltS28_sp4_ok_s3 <|
  ltS28_sp4_ok_s4 <|
  ltS28_sp4_ok_s5 <|
  ltS28_sp4_ok_s6 <|
  ltS28_sp4_ok_s7 <|
  ltS28_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
