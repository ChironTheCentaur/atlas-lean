/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S107bbCore

/-!
# Mixed Odd Chunk 4 for `[0.518225,0.5184]x[1.3935,1.394]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6s1_07bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s1_07bb_od4_0 :
    b6s1_07bb_odBoxOk 4
      ⟨160, 161, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_1 :
    b6s1_07bb_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_2 :
    b6s1_07bb_odBoxOk 4
      ⟨163, 165, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_3 :
    b6s1_07bb_odBoxOk 4
      ⟨165, 169, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_4 :
    b6s1_07bb_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_5 :
    b6s1_07bb_odBoxOk 4
      ⟨173, 177, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_6 :
    b6s1_07bb_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_7 :
    b6s1_07bb_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_8 :
    b6s1_07bb_odBoxOk 4
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_9 :
    b6s1_07bb_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_10 :
    b6s1_07bb_odBoxOk 4
      ⟨185, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_11 :
    b6s1_07bb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_12 :
    b6s1_07bb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_13 :
    b6s1_07bb_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_14 :
    b6s1_07bb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_15 :
    b6s1_07bb_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_16 :
    b6s1_07bb_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_17 :
    b6s1_07bb_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_18 :
    b6s1_07bb_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_19 :
    b6s1_07bb_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_20 :
    b6s1_07bb_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_21 :
    b6s1_07bb_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_22 :
    b6s1_07bb_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_23 :
    b6s1_07bb_odBoxOk 4
      ⟨782, 783, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_24 :
    b6s1_07bb_odBoxOk 4
      ⟨1566, 1567, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_25 :
    b6s1_07bb_odBoxOk 4
      ⟨1567, 1568, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_26 :
    b6s1_07bb_odBoxOk 4
      ⟨1568, 1569, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_27 :
    b6s1_07bb_odBoxOk 4
      ⟨3138, 3139, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_28 :
    b6s1_07bb_odBoxOk 4
      ⟨3139, 3140, 512, 48, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_29 :
    b6s1_07bb_odBoxOk 4
      ⟨6280, 6281, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_30 :
    b6s1_07bb_odBoxOk 4
      ⟨6281, 6283, 1024, 48, 19, 2, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_31 :
    b6s1_07bb_odBoxOk 4
      ⟨6283, 6285, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_32 :
    b6s1_07bb_odBoxOk 4
      ⟨6285, 6289, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_33 :
    b6s1_07bb_odBoxOk 4
      ⟨6289, 6293, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_34 :
    b6s1_07bb_odBoxOk 4
      ⟨6293, 6301, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_35 :
    b6s1_07bb_odBoxOk 4
      ⟨6301, 6309, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_36 :
    b6s1_07bb_odBoxOk 4
      ⟨6309, 6325, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_37 :
    b6s1_07bb_odBoxOk 4
      ⟨6325, 6341, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_38 :
    b6s1_07bb_odBoxOk 4
      ⟨6341, 6357, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_39 :
    b6s1_07bb_odBoxOk 4
      ⟨6357, 6373, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_40 :
    b6s1_07bb_odBoxOk 4
      ⟨6373, 6405, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_41 :
    b6s1_07bb_odBoxOk 4
      ⟨6405, 6437, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_42 :
    b6s1_07bb_odBoxOk 4
      ⟨6437, 6469, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_43 :
    b6s1_07bb_odBoxOk 4
      ⟨6469, 6501, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_44 :
    b6s1_07bb_odBoxOk 4
      ⟨6501, 6565, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_45 :
    b6s1_07bb_odBoxOk 4
      ⟨6565, 6629, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_46 :
    b6s1_07bb_odBoxOk 4
      ⟨6629, 6693, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_47 :
    b6s1_07bb_odBoxOk 4
      ⟨6693, 6757, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_48 :
    b6s1_07bb_odBoxOk 4
      ⟨6757, 6821, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_49 :
    b6s1_07bb_odBoxOk 4
      ⟨6821, 6885, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_50 :
    b6s1_07bb_odBoxOk 4
      ⟨6885, 6949, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_51 :
    b6s1_07bb_odBoxOk 4
      ⟨6949, 7013, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_52 :
    b6s1_07bb_odBoxOk 4
      ⟨7013, 7141, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_53 :
    b6s1_07bb_odBoxOk 4
      ⟨7141, 7269, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_54 :
    b6s1_07bb_odBoxOk 4
      ⟨7269, 7397, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_55 :
    b6s1_07bb_odBoxOk 4
      ⟨7397, 7525, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_56 :
    b6s1_07bb_odBoxOk 4
      ⟨7525, 7653, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_57 :
    b6s1_07bb_odBoxOk 4
      ⟨7653, 7781, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_58 :
    b6s1_07bb_odBoxOk 4
      ⟨7781, 7909, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_59 :
    b6s1_07bb_odBoxOk 4
      ⟨7909, 8037, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_60 :
    b6s1_07bb_odBoxOk 4
      ⟨8037, 8165, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_61 :
    b6s1_07bb_odBoxOk 4
      ⟨8165, 8293, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_62 :
    b6s1_07bb_odBoxOk 4
      ⟨8293, 8421, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_63 :
    b6s1_07bb_odBoxOk 4
      ⟨8421, 8549, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_64 :
    b6s1_07bb_odBoxOk 4
      ⟨8549, 8677, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_65 :
    b6s1_07bb_odBoxOk 4
      ⟨8677, 8805, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_66 :
    b6s1_07bb_odBoxOk 4
      ⟨8805, 8933, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_67 :
    b6s1_07bb_odBoxOk 4
      ⟨8933, 9061, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_68 :
    b6s1_07bb_odBoxOk 4
      ⟨9061, 9189, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_69 :
    b6s1_07bb_odBoxOk 4
      ⟨9189, 9317, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_70 :
    b6s1_07bb_odBoxOk 4
      ⟨9317, 9445, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_71 :
    b6s1_07bb_odBoxOk 4
      ⟨9445, 9573, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_72 :
    b6s1_07bb_odBoxOk 4
      ⟨9573, 9701, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_73 :
    b6s1_07bb_odBoxOk 4
      ⟨9701, 9829, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_74 :
    b6s1_07bb_odBoxOk 4
      ⟨9829, 9957, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_75 :
    b6s1_07bb_odBoxOk 4
      ⟨9957, 10085, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_76 :
    b6s1_07bb_odBoxOk 4
      ⟨10085, 10213, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_77 :
    b6s1_07bb_odBoxOk 4
      ⟨10213, 10341, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_78 :
    b6s1_07bb_odBoxOk 4
      ⟨10341, 10405, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_79 :
    b6s1_07bb_odBoxOk 4
      ⟨10405, 10469, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_80 :
    b6s1_07bb_odBoxOk 4
      ⟨10469, 10533, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_81 :
    b6s1_07bb_odBoxOk 4
      ⟨10533, 10597, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_82 :
    b6s1_07bb_odBoxOk 4
      ⟨10597, 10661, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_83 :
    b6s1_07bb_odBoxOk 4
      ⟨10661, 10725, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_84 :
    b6s1_07bb_odBoxOk 4
      ⟨10725, 10789, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_85 :
    b6s1_07bb_odBoxOk 4
      ⟨10789, 10853, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_86 :
    b6s1_07bb_odBoxOk 4
      ⟨10853, 10917, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_87 :
    b6s1_07bb_odBoxOk 4
      ⟨10917, 10981, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_88 :
    b6s1_07bb_odBoxOk 4
      ⟨10981, 11045, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_89 :
    b6s1_07bb_odBoxOk 4
      ⟨11045, 11109, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_90 :
    b6s1_07bb_odBoxOk 4
      ⟨11109, 11173, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_91 :
    b6s1_07bb_odBoxOk 4
      ⟨11173, 11237, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_92 :
    b6s1_07bb_odBoxOk 4
      ⟨11237, 11301, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_93 :
    b6s1_07bb_odBoxOk 4
      ⟨11301, 11365, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_94 :
    b6s1_07bb_odBoxOk 4
      ⟨11365, 11429, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_95 :
    b6s1_07bb_odBoxOk 4
      ⟨11429, 11493, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_96 :
    b6s1_07bb_odBoxOk 4
      ⟨11493, 11557, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_97 :
    b6s1_07bb_odBoxOk 4
      ⟨11557, 11621, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_98 :
    b6s1_07bb_odBoxOk 4
      ⟨11621, 11685, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_99 :
    b6s1_07bb_odBoxOk 4
      ⟨11685, 11749, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_100 :
    b6s1_07bb_odBoxOk 4
      ⟨11749, 11877, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_101 :
    b6s1_07bb_odBoxOk 4
      ⟨11877, 12005, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_102 :
    b6s1_07bb_odBoxOk 4
      ⟨12005, 12133, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_103 :
    b6s1_07bb_odBoxOk 4
      ⟨12133, 12261, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_104 :
    b6s1_07bb_odBoxOk 4
      ⟨12261, 12389, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_105 :
    b6s1_07bb_odBoxOk 4
      ⟨12389, 12517, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_106 :
    b6s1_07bb_odBoxOk 4
      ⟨12517, 12645, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_107 :
    b6s1_07bb_odBoxOk 4
      ⟨12645, 12773, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_108 :
    b6s1_07bb_odBoxOk 4
      ⟨12773, 12901, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_109 :
    b6s1_07bb_odBoxOk 4
      ⟨12901, 13157, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_110 :
    b6s1_07bb_odBoxOk 4
      ⟨13157, 13413, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_111 :
    b6s1_07bb_odBoxOk 4
      ⟨13413, 13669, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_112 :
    b6s1_07bb_odBoxOk 4
      ⟨13669, 13925, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_113 :
    b6s1_07bb_odBoxOk 4
      ⟨13925, 14181, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_114 :
    b6s1_07bb_odBoxOk 4
      ⟨14181, 14437, 1024, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_115 :
    b6s1_07bb_odBoxOk 4
      ⟨14437, 14693, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_116 :
    b6s1_07bb_odBoxOk 4
      ⟨14693, 14949, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_117 :
    b6s1_07bb_odBoxOk 4
      ⟨14949, 15205, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_118 :
    b6s1_07bb_odBoxOk 4
      ⟨15205, 15461, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_119 :
    b6s1_07bb_odBoxOk 4
      ⟨15461, 15973, 1024, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_120 :
    b6s1_07bb_odBoxOk 4
      ⟨15973, 16485, 1024, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_121 :
    b6s1_07bb_odBoxOk 4
      ⟨16485, 16997, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_122 :
    b6s1_07bb_odBoxOk 4
      ⟨16997, 17509, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_123 :
    b6s1_07bb_odBoxOk 4
      ⟨17509, 18021, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_124 :
    b6s1_07bb_odBoxOk 4
      ⟨18021, 18533, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_125 :
    b6s1_07bb_odBoxOk 4
      ⟨18533, 19045, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_126 :
    b6s1_07bb_odBoxOk 4
      ⟨19045, 19557, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_127 :
    b6s1_07bb_odBoxOk 4
      ⟨19557, 20069, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_128 :
    b6s1_07bb_odBoxOk 4
      ⟨20069, 20581, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_129 :
    b6s1_07bb_odBoxOk 4
      ⟨20581, 21093, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_130 :
    b6s1_07bb_odBoxOk 4
      ⟨21093, 21605, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_131 :
    b6s1_07bb_odBoxOk 4
      ⟨21605, 22629, 1024, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_132 :
    b6s1_07bb_odBoxOk 4
      ⟨22629, 23653, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_133 :
    b6s1_07bb_odBoxOk 4
      ⟨23653, 24677, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_134 :
    b6s1_07bb_odBoxOk 4
      ⟨24677, 25701, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_135 :
    b6s1_07bb_odBoxOk 4
      ⟨25701, 26725, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_136 :
    b6s1_07bb_odBoxOk 4
      ⟨26725, 27749, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_137 :
    b6s1_07bb_odBoxOk 4
      ⟨27749, 28773, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_138 :
    b6s1_07bb_odBoxOk 4
      ⟨28773, 29797, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_139 :
    b6s1_07bb_odBoxOk 4
      ⟨29797, 30821, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_140 :
    b6s1_07bb_odBoxOk 4
      ⟨30821, 31845, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_141 :
    b6s1_07bb_odBoxOk 4
      ⟨31845, 32869, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_142 :
    b6s1_07bb_odBoxOk 4
      ⟨32869, 33893, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_143 :
    b6s1_07bb_odBoxOk 4
      ⟨33893, 34917, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_144 :
    b6s1_07bb_odBoxOk 4
      ⟨34917, 36965, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_145 :
    b6s1_07bb_odBoxOk 4
      ⟨36965, 39013, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_146 :
    b6s1_07bb_odBoxOk 4
      ⟨39013, 41061, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_147 :
    b6s1_07bb_odBoxOk 4
      ⟨41061, 43109, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_148 :
    b6s1_07bb_odBoxOk 4
      ⟨43109, 45157, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_149 :
    b6s1_07bb_odBoxOk 4
      ⟨90314, 94309, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_150 :
    b6s1_07bb_odBoxOk 4
      ⟨94309, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 4
      48 1
      8037 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 4
      48 1
      5 1 (b6s1_07bb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_59 <|
  hr
private theorem b6s1_07bb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 4
      48 1
      15973 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 4
      48 1
      8037 1024 (b6s1_07bb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_119 <|
  hr
private theorem b6s1_07bb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 4
      48 1
      15973 1024 b6s1_07bb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od4_150 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s1_07bb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 4
      48 1
      5 1 b6s1_07bb_od4_boxes = true :=
  b6s1_07bb_od4_ok_s0 <|
  b6s1_07bb_od4_ok_s1 <|
  b6s1_07bb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
