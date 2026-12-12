/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204bbabaCore

/-!
# Mixed Odd Chunk 6 for `[0.516875,0.517]x[1.406,1.406125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t12_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_04bbaba_od6_0 :
    m9t12_04bbaba_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_1 :
    m9t12_04bbaba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_2 :
    m9t12_04bbaba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_3 :
    m9t12_04bbaba_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_4 :
    m9t12_04bbaba_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_5 :
    m9t12_04bbaba_odBoxOk 6
      ⟨117, 118, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_6 :
    m9t12_04bbaba_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_7 :
    m9t12_04bbaba_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_8 :
    m9t12_04bbaba_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_9 :
    m9t12_04bbaba_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_10 :
    m9t12_04bbaba_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_11 :
    m9t12_04bbaba_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_12 :
    m9t12_04bbaba_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_13 :
    m9t12_04bbaba_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_14 :
    m9t12_04bbaba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_15 :
    m9t12_04bbaba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_16 :
    m9t12_04bbaba_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_17 :
    m9t12_04bbaba_odBoxOk 6
      ⟨249, 250, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_18 :
    m9t12_04bbaba_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_19 :
    m9t12_04bbaba_odBoxOk 6
      ⟨251, 252, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_20 :
    m9t12_04bbaba_odBoxOk 6
      ⟨252, 253, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_21 :
    m9t12_04bbaba_odBoxOk 6
      ⟨253, 254, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_22 :
    m9t12_04bbaba_odBoxOk 6
      ⟨254, 255, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_23 :
    m9t12_04bbaba_odBoxOk 6
      ⟨255, 256, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_24 :
    m9t12_04bbaba_odBoxOk 6
      ⟨256, 257, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_25 :
    m9t12_04bbaba_odBoxOk 6
      ⟨514, 515, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_26 :
    m9t12_04bbaba_odBoxOk 6
      ⟨515, 516, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_27 :
    m9t12_04bbaba_odBoxOk 6
      ⟨516, 517, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_28 :
    m9t12_04bbaba_odBoxOk 6
      ⟨517, 518, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_29 :
    m9t12_04bbaba_odBoxOk 6
      ⟨518, 519, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_30 :
    m9t12_04bbaba_odBoxOk 6
      ⟨519, 520, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_31 :
    m9t12_04bbaba_odBoxOk 6
      ⟨520, 521, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_32 :
    m9t12_04bbaba_odBoxOk 6
      ⟨521, 522, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_33 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1044, 1045, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_34 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1045, 1046, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_35 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1046, 1047, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_36 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1047, 1048, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_37 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1048, 1049, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_38 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1049, 1050, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_39 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1050, 1051, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_40 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1051, 1052, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_41 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1052, 1053, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_42 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1053, 1054, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_43 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1054, 1055, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_44 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1055, 1056, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_45 :
    m9t12_04bbaba_odBoxOk 6
      ⟨528, 529, 64, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_46 :
    m9t12_04bbaba_odBoxOk 6
      ⟨529, 530, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_47 :
    m9t12_04bbaba_odBoxOk 6
      ⟨530, 531, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_48 :
    m9t12_04bbaba_odBoxOk 6
      ⟨531, 532, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_49 :
    m9t12_04bbaba_odBoxOk 6
      ⟨532, 533, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_50 :
    m9t12_04bbaba_odBoxOk 6
      ⟨533, 534, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_51 :
    m9t12_04bbaba_odBoxOk 6
      ⟨534, 535, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_52 :
    m9t12_04bbaba_odBoxOk 6
      ⟨535, 537, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_53 :
    m9t12_04bbaba_odBoxOk 6
      ⟨537, 539, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_54 :
    m9t12_04bbaba_odBoxOk 6
      ⟨539, 541, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_55 :
    m9t12_04bbaba_odBoxOk 6
      ⟨541, 543, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_56 :
    m9t12_04bbaba_odBoxOk 6
      ⟨543, 545, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_57 :
    m9t12_04bbaba_odBoxOk 6
      ⟨545, 547, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_58 :
    m9t12_04bbaba_odBoxOk 6
      ⟨547, 549, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_59 :
    m9t12_04bbaba_odBoxOk 6
      ⟨549, 551, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_60 :
    m9t12_04bbaba_odBoxOk 6
      ⟨551, 555, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_61 :
    m9t12_04bbaba_odBoxOk 6
      ⟨555, 559, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_62 :
    m9t12_04bbaba_odBoxOk 6
      ⟨559, 563, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_63 :
    m9t12_04bbaba_odBoxOk 6
      ⟨563, 567, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_64 :
    m9t12_04bbaba_odBoxOk 6
      ⟨567, 571, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_65 :
    m9t12_04bbaba_odBoxOk 6
      ⟨571, 575, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_66 :
    m9t12_04bbaba_odBoxOk 6
      ⟨575, 579, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_67 :
    m9t12_04bbaba_odBoxOk 6
      ⟨579, 583, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_68 :
    m9t12_04bbaba_odBoxOk 6
      ⟨583, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_69 :
    m9t12_04bbaba_odBoxOk 6
      ⟨587, 595, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_70 :
    m9t12_04bbaba_odBoxOk 6
      ⟨595, 603, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_71 :
    m9t12_04bbaba_odBoxOk 6
      ⟨603, 611, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_72 :
    m9t12_04bbaba_odBoxOk 6
      ⟨611, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_73 :
    m9t12_04bbaba_odBoxOk 6
      ⟨619, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_74 :
    m9t12_04bbaba_odBoxOk 6
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_75 :
    m9t12_04bbaba_odBoxOk 6
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_76 :
    m9t12_04bbaba_odBoxOk 6
      ⟨643, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_77 :
    m9t12_04bbaba_odBoxOk 6
      ⟨651, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_78 :
    m9t12_04bbaba_odBoxOk 6
      ⟨659, 667, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_79 :
    m9t12_04bbaba_odBoxOk 6
      ⟨667, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_80 :
    m9t12_04bbaba_odBoxOk 6
      ⟨683, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_81 :
    m9t12_04bbaba_odBoxOk 6
      ⟨699, 715, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_82 :
    m9t12_04bbaba_odBoxOk 6
      ⟨715, 731, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_83 :
    m9t12_04bbaba_odBoxOk 6
      ⟨731, 747, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_84 :
    m9t12_04bbaba_odBoxOk 6
      ⟨747, 763, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_85 :
    m9t12_04bbaba_odBoxOk 6
      ⟨763, 779, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_86 :
    m9t12_04bbaba_odBoxOk 6
      ⟨779, 795, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_87 :
    m9t12_04bbaba_odBoxOk 6
      ⟨795, 811, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_88 :
    m9t12_04bbaba_odBoxOk 6
      ⟨811, 827, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_89 :
    m9t12_04bbaba_odBoxOk 6
      ⟨827, 859, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_90 :
    m9t12_04bbaba_odBoxOk 6
      ⟨859, 891, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_91 :
    m9t12_04bbaba_odBoxOk 6
      ⟨891, 923, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_92 :
    m9t12_04bbaba_odBoxOk 6
      ⟨923, 955, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_93 :
    m9t12_04bbaba_odBoxOk 6
      ⟨955, 987, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_94 :
    m9t12_04bbaba_odBoxOk 6
      ⟨987, 1019, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_95 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1019, 1051, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_96 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1051, 1083, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_97 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1083, 1115, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_98 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1115, 1179, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_99 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1179, 1243, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_100 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1243, 1307, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_101 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1307, 1371, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_102 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1371, 1435, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_103 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1435, 1499, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_104 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1499, 1563, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_105 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1563, 1627, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_106 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1627, 1755, 64, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_107 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1755, 1883, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_108 :
    m9t12_04bbaba_odBoxOk 6
      ⟨1883, 2011, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_109 :
    m9t12_04bbaba_odBoxOk 6
      ⟨2011, 2139, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_110 :
    m9t12_04bbaba_odBoxOk 6
      ⟨2139, 2267, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_111 :
    m9t12_04bbaba_odBoxOk 6
      ⟨2267, 2395, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_112 :
    m9t12_04bbaba_odBoxOk 6
      ⟨2395, 2523, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_113 :
    m9t12_04bbaba_odBoxOk 6
      ⟨2523, 2651, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_114 :
    m9t12_04bbaba_odBoxOk 6
      ⟨2651, 2907, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_115 :
    m9t12_04bbaba_odBoxOk 6
      ⟨2907, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbaba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbaba_pPos m9t12_04bbaba_pNeg m9t12_04bbaba_pPosCol m9t12_04bbaba_pNegCol
      4135 4136 11248 11249 8000 6
      48 1
      551 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbaba_pPos m9t12_04bbaba_pNeg m9t12_04bbaba_pPosCol m9t12_04bbaba_pNegCol
      4135 4136 11248 11249 8000 6
      48 1
      7 1 (m9t12_04bbaba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_59 <|
  hr
private theorem m9t12_04bbaba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbaba_pPos m9t12_04bbaba_pNeg m9t12_04bbaba_pPosCol m9t12_04bbaba_pNegCol
      4135 4136 11248 11249 8000 6
      48 1
      551 64 m9t12_04bbaba_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbaba_od6_115 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t12_04bbaba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbaba_pPos m9t12_04bbaba_pNeg m9t12_04bbaba_pPosCol m9t12_04bbaba_pNegCol
      4135 4136 11248 11249 8000 6
      48 1
      7 1 m9t12_04bbaba_od6_boxes = true :=
  m9t12_04bbaba_od6_ok_s0 <|
  m9t12_04bbaba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
