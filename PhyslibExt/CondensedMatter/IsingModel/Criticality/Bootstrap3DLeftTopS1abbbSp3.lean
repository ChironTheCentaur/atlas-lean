/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbbCore

/-!
# Single Spin Chunk 3 for `[0.5013125, 0.5015] (Δ_ε ≥ 1.0900)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS1abbb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abbb_sp8_0 :
    ltS1abbb_boxOk 8 ⟨9216, 9217, 1024, 16, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_1 :
    ltS1abbb_boxOk 8 ⟨9217, 9219, 1024, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_2 :
    ltS1abbb_boxOk 8 ⟨9219, 9223, 1024, 16, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_3 :
    ltS1abbb_boxOk 8 ⟨9223, 9227, 1024, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_4 :
    ltS1abbb_boxOk 8 ⟨9227, 9231, 1024, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_5 :
    ltS1abbb_boxOk 8 ⟨9231, 9235, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_6 :
    ltS1abbb_boxOk 8 ⟨9235, 9243, 1024, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_7 :
    ltS1abbb_boxOk 8 ⟨9243, 9251, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_8 :
    ltS1abbb_boxOk 8 ⟨9251, 9259, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_9 :
    ltS1abbb_boxOk 8 ⟨9259, 9267, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_10 :
    ltS1abbb_boxOk 8 ⟨9267, 9275, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_11 :
    ltS1abbb_boxOk 8 ⟨9275, 9283, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_12 :
    ltS1abbb_boxOk 8 ⟨9283, 9299, 1024, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_13 :
    ltS1abbb_boxOk 8 ⟨9299, 9315, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_14 :
    ltS1abbb_boxOk 8 ⟨9315, 9331, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_15 :
    ltS1abbb_boxOk 8 ⟨9331, 9347, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_16 :
    ltS1abbb_boxOk 8 ⟨9347, 9363, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_17 :
    ltS1abbb_boxOk 8 ⟨9363, 9379, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_18 :
    ltS1abbb_boxOk 8 ⟨9379, 9395, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_19 :
    ltS1abbb_boxOk 8 ⟨9395, 9411, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_20 :
    ltS1abbb_boxOk 8 ⟨9411, 9427, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_21 :
    ltS1abbb_boxOk 8 ⟨9427, 9443, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_22 :
    ltS1abbb_boxOk 8 ⟨9443, 9475, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_23 :
    ltS1abbb_boxOk 8 ⟨9475, 9507, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_24 :
    ltS1abbb_boxOk 8 ⟨9507, 9539, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_25 :
    ltS1abbb_boxOk 8 ⟨9539, 9571, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_26 :
    ltS1abbb_boxOk 8 ⟨9571, 9603, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_27 :
    ltS1abbb_boxOk 8 ⟨9603, 9635, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_28 :
    ltS1abbb_boxOk 8 ⟨9635, 9667, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_29 :
    ltS1abbb_boxOk 8 ⟨9667, 9699, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_30 :
    ltS1abbb_boxOk 8 ⟨9699, 9731, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_31 :
    ltS1abbb_boxOk 8 ⟨9731, 9763, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_32 :
    ltS1abbb_boxOk 8 ⟨9763, 9795, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_33 :
    ltS1abbb_boxOk 8 ⟨9795, 9827, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_34 :
    ltS1abbb_boxOk 8 ⟨9827, 9859, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_35 :
    ltS1abbb_boxOk 8 ⟨9859, 9891, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_36 :
    ltS1abbb_boxOk 8 ⟨9891, 9923, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_37 :
    ltS1abbb_boxOk 8 ⟨9923, 9955, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_38 :
    ltS1abbb_boxOk 8 ⟨9955, 9987, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_39 :
    ltS1abbb_boxOk 8 ⟨9987, 10019, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_40 :
    ltS1abbb_boxOk 8 ⟨10019, 10051, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_41 :
    ltS1abbb_boxOk 8 ⟨10051, 10115, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_42 :
    ltS1abbb_boxOk 8 ⟨10115, 10179, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_43 :
    ltS1abbb_boxOk 8 ⟨10179, 10243, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_44 :
    ltS1abbb_boxOk 8 ⟨10243, 10307, 1024, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_45 :
    ltS1abbb_boxOk 8 ⟨10307, 10371, 1024, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_46 :
    ltS1abbb_boxOk 8 ⟨10371, 10435, 1024, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_47 :
    ltS1abbb_boxOk 8 ⟨10435, 10499, 1024, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_48 :
    ltS1abbb_boxOk 8 ⟨10499, 10563, 1024, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_49 :
    ltS1abbb_boxOk 8 ⟨10563, 10627, 1024, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_50 :
    ltS1abbb_boxOk 8 ⟨10627, 10691, 1024, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_51 :
    ltS1abbb_boxOk 8 ⟨10691, 10755, 1024, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_52 :
    ltS1abbb_boxOk 8 ⟨10755, 10819, 1024, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_53 :
    ltS1abbb_boxOk 8 ⟨10819, 10883, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_54 :
    ltS1abbb_boxOk 8 ⟨10883, 10947, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_55 :
    ltS1abbb_boxOk 8 ⟨10947, 11011, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_56 :
    ltS1abbb_boxOk 8 ⟨11011, 11075, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_57 :
    ltS1abbb_boxOk 8 ⟨11075, 11139, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_58 :
    ltS1abbb_boxOk 8 ⟨11139, 11203, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_59 :
    ltS1abbb_boxOk 8 ⟨11203, 11267, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_60 :
    ltS1abbb_boxOk 8 ⟨11267, 11331, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_61 :
    ltS1abbb_boxOk 8 ⟨11331, 11395, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_62 :
    ltS1abbb_boxOk 8 ⟨11395, 11459, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_63 :
    ltS1abbb_boxOk 8 ⟨11459, 11523, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_64 :
    ltS1abbb_boxOk 8 ⟨11523, 11587, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_65 :
    ltS1abbb_boxOk 8 ⟨11587, 11651, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_66 :
    ltS1abbb_boxOk 8 ⟨11651, 11715, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_67 :
    ltS1abbb_boxOk 8 ⟨11715, 11779, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_68 :
    ltS1abbb_boxOk 8 ⟨11779, 11843, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_69 :
    ltS1abbb_boxOk 8 ⟨11843, 11907, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_70 :
    ltS1abbb_boxOk 8 ⟨11907, 11971, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_71 :
    ltS1abbb_boxOk 8 ⟨11971, 12035, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_72 :
    ltS1abbb_boxOk 8 ⟨12035, 12099, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_73 :
    ltS1abbb_boxOk 8 ⟨12099, 12163, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_74 :
    ltS1abbb_boxOk 8 ⟨12163, 12227, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_75 :
    ltS1abbb_boxOk 8 ⟨12227, 12291, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_76 :
    ltS1abbb_boxOk 8 ⟨12291, 12355, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_77 :
    ltS1abbb_boxOk 8 ⟨12355, 12419, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_78 :
    ltS1abbb_boxOk 8 ⟨12419, 12483, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_79 :
    ltS1abbb_boxOk 8 ⟨12483, 12547, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_80 :
    ltS1abbb_boxOk 8 ⟨12547, 12675, 1024, 14, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_81 :
    ltS1abbb_boxOk 8 ⟨12675, 12803, 1024, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_82 :
    ltS1abbb_boxOk 8 ⟨12803, 12931, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_83 :
    ltS1abbb_boxOk 8 ⟨12931, 13059, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_84 :
    ltS1abbb_boxOk 8 ⟨13059, 13187, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_85 :
    ltS1abbb_boxOk 8 ⟨13187, 13315, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_86 :
    ltS1abbb_boxOk 8 ⟨13315, 13443, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_87 :
    ltS1abbb_boxOk 8 ⟨13443, 13571, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_88 :
    ltS1abbb_boxOk 8 ⟨13571, 13699, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_89 :
    ltS1abbb_boxOk 8 ⟨13699, 13827, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_90 :
    ltS1abbb_boxOk 8 ⟨13827, 13955, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_91 :
    ltS1abbb_boxOk 8 ⟨13955, 14083, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_92 :
    ltS1abbb_boxOk 8 ⟨14083, 14211, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_93 :
    ltS1abbb_boxOk 8 ⟨14211, 14339, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_94 :
    ltS1abbb_boxOk 8 ⟨14339, 14467, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_95 :
    ltS1abbb_boxOk 8 ⟨14467, 14723, 1024, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_96 :
    ltS1abbb_boxOk 8 ⟨14723, 14979, 1024, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_97 :
    ltS1abbb_boxOk 8 ⟨14979, 15235, 1024, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_98 :
    ltS1abbb_boxOk 8 ⟨15235, 15491, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_99 :
    ltS1abbb_boxOk 8 ⟨15491, 15747, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_100 :
    ltS1abbb_boxOk 8 ⟨15747, 16003, 1024, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_101 :
    ltS1abbb_boxOk 8 ⟨16003, 16259, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_102 :
    ltS1abbb_boxOk 8 ⟨16259, 16515, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_103 :
    ltS1abbb_boxOk 8 ⟨16515, 16771, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_104 :
    ltS1abbb_boxOk 8 ⟨16771, 17027, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_105 :
    ltS1abbb_boxOk 8 ⟨17027, 17283, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_106 :
    ltS1abbb_boxOk 8 ⟨17283, 17539, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_107 :
    ltS1abbb_boxOk 8 ⟨17539, 18051, 1024, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_108 :
    ltS1abbb_boxOk 8 ⟨18051, 18563, 1024, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_109 :
    ltS1abbb_boxOk 8 ⟨18563, 19075, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_110 :
    ltS1abbb_boxOk 8 ⟨19075, 19587, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_111 :
    ltS1abbb_boxOk 8 ⟨19587, 20099, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_112 :
    ltS1abbb_boxOk 8 ⟨20099, 20611, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_113 :
    ltS1abbb_boxOk 8 ⟨20611, 21123, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_114 :
    ltS1abbb_boxOk 8 ⟨21123, 21635, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_115 :
    ltS1abbb_boxOk 8 ⟨21635, 22147, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_116 :
    ltS1abbb_boxOk 8 ⟨22147, 22659, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_117 :
    ltS1abbb_boxOk 8 ⟨22659, 23171, 1024, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_118 :
    ltS1abbb_boxOk 8 ⟨23171, 24195, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_119 :
    ltS1abbb_boxOk 8 ⟨24195, 25219, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_120 :
    ltS1abbb_boxOk 8 ⟨25219, 26243, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_121 :
    ltS1abbb_boxOk 8 ⟨26243, 27267, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_122 :
    ltS1abbb_boxOk 8 ⟨27267, 28291, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_123 :
    ltS1abbb_boxOk 8 ⟨28291, 29315, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_124 :
    ltS1abbb_boxOk 8 ⟨29315, 30339, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_125 :
    ltS1abbb_boxOk 8 ⟨30339, 31363, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_126 :
    ltS1abbb_boxOk 8 ⟨31363, 32387, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_127 :
    ltS1abbb_boxOk 8 ⟨32387, 33411, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_128 :
    ltS1abbb_boxOk 8 ⟨33411, 35459, 1024, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_129 :
    ltS1abbb_boxOk 8 ⟨35459, 37507, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_130 :
    ltS1abbb_boxOk 8 ⟨75014, 78467, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_131 :
    ltS1abbb_boxOk 8 ⟨78467, 81920, 2048, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      8 40 1
      11267 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      8 40 1
      9 1 (ltS1abbb_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_59 <|
  hr
private theorem ltS1abbb_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      8 40 1
      25219 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      8 40 1
      11267 1024 (ltS1abbb_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_119 <|
  hr
private theorem ltS1abbb_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      8 40 1
      25219 1024 ltS1abbb_sp8_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp8_131 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1abbb_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      8 40 1
      9 1 ltS1abbb_sp8_boxes = true :=
  ltS1abbb_sp8_ok_s0 <|
  ltS1abbb_sp8_ok_s1 <|
  ltS1abbb_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
