/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4CZ00Core

/-!
# Mixed Odd Chunk 7 for `[0.51735,0.5177]x[1.399,1.3991]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6r4cz_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4cz_00_od7_0 :
    b6r4cz_00_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_1 :
    b6r4cz_00_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_2 :
    b6r4cz_00_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_3 :
    b6r4cz_00_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_4 :
    b6r4cz_00_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_5 :
    b6r4cz_00_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_6 :
    b6r4cz_00_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_7 :
    b6r4cz_00_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_8 :
    b6r4cz_00_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_9 :
    b6r4cz_00_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_10 :
    b6r4cz_00_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_11 :
    b6r4cz_00_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_12 :
    b6r4cz_00_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_13 :
    b6r4cz_00_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_14 :
    b6r4cz_00_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_15 :
    b6r4cz_00_odBoxOk 7
      ⟨279, 280, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_16 :
    b6r4cz_00_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_17 :
    b6r4cz_00_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_18 :
    b6r4cz_00_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_19 :
    b6r4cz_00_odBoxOk 7
      ⟨563, 564, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_20 :
    b6r4cz_00_odBoxOk 7
      ⟨1128, 1129, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_21 :
    b6r4cz_00_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_22 :
    b6r4cz_00_odBoxOk 7
      ⟨1130, 1131, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_23 :
    b6r4cz_00_odBoxOk 7
      ⟨1131, 1132, 128, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_24 :
    b6r4cz_00_odBoxOk 7
      ⟨2264, 2265, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_25 :
    b6r4cz_00_odBoxOk 7
      ⟨2265, 2266, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_26 :
    b6r4cz_00_odBoxOk 7
      ⟨2266, 2267, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_27 :
    b6r4cz_00_odBoxOk 7
      ⟨2267, 2268, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_28 :
    b6r4cz_00_odBoxOk 7
      ⟨2268, 2269, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_29 :
    b6r4cz_00_odBoxOk 7
      ⟨2269, 2271, 256, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_30 :
    b6r4cz_00_odBoxOk 7
      ⟨2271, 2273, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_31 :
    b6r4cz_00_odBoxOk 7
      ⟨2273, 2275, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_32 :
    b6r4cz_00_odBoxOk 7
      ⟨2275, 2279, 256, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_33 :
    b6r4cz_00_odBoxOk 7
      ⟨2279, 2283, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_34 :
    b6r4cz_00_odBoxOk 7
      ⟨2283, 2287, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_35 :
    b6r4cz_00_odBoxOk 7
      ⟨2287, 2291, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_36 :
    b6r4cz_00_odBoxOk 7
      ⟨2291, 2299, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_37 :
    b6r4cz_00_odBoxOk 7
      ⟨2299, 2307, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_38 :
    b6r4cz_00_odBoxOk 7
      ⟨2307, 2315, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_39 :
    b6r4cz_00_odBoxOk 7
      ⟨2315, 2323, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_40 :
    b6r4cz_00_odBoxOk 7
      ⟨2323, 2331, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_41 :
    b6r4cz_00_odBoxOk 7
      ⟨2331, 2339, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_42 :
    b6r4cz_00_odBoxOk 7
      ⟨2339, 2355, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_43 :
    b6r4cz_00_odBoxOk 7
      ⟨2355, 2371, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_44 :
    b6r4cz_00_odBoxOk 7
      ⟨2371, 2387, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_45 :
    b6r4cz_00_odBoxOk 7
      ⟨2387, 2403, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_46 :
    b6r4cz_00_odBoxOk 7
      ⟨2403, 2419, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_47 :
    b6r4cz_00_odBoxOk 7
      ⟨2419, 2435, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_48 :
    b6r4cz_00_odBoxOk 7
      ⟨2435, 2451, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_49 :
    b6r4cz_00_odBoxOk 7
      ⟨2451, 2467, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_50 :
    b6r4cz_00_odBoxOk 7
      ⟨2467, 2499, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_51 :
    b6r4cz_00_odBoxOk 7
      ⟨2499, 2531, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_52 :
    b6r4cz_00_odBoxOk 7
      ⟨2531, 2563, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_53 :
    b6r4cz_00_odBoxOk 7
      ⟨2563, 2595, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_54 :
    b6r4cz_00_odBoxOk 7
      ⟨2595, 2627, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_55 :
    b6r4cz_00_odBoxOk 7
      ⟨2627, 2659, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_56 :
    b6r4cz_00_odBoxOk 7
      ⟨2659, 2691, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_57 :
    b6r4cz_00_odBoxOk 7
      ⟨2691, 2723, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_58 :
    b6r4cz_00_odBoxOk 7
      ⟨2723, 2755, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_59 :
    b6r4cz_00_odBoxOk 7
      ⟨2755, 2787, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_60 :
    b6r4cz_00_odBoxOk 7
      ⟨2787, 2819, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_61 :
    b6r4cz_00_odBoxOk 7
      ⟨2819, 2851, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_62 :
    b6r4cz_00_odBoxOk 7
      ⟨2851, 2915, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_63 :
    b6r4cz_00_odBoxOk 7
      ⟨2915, 2979, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_64 :
    b6r4cz_00_odBoxOk 7
      ⟨2979, 3043, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_65 :
    b6r4cz_00_odBoxOk 7
      ⟨3043, 3107, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_66 :
    b6r4cz_00_odBoxOk 7
      ⟨3107, 3171, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_67 :
    b6r4cz_00_odBoxOk 7
      ⟨3171, 3235, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_68 :
    b6r4cz_00_odBoxOk 7
      ⟨3235, 3299, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_69 :
    b6r4cz_00_odBoxOk 7
      ⟨3299, 3363, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_70 :
    b6r4cz_00_odBoxOk 7
      ⟨3363, 3427, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_71 :
    b6r4cz_00_odBoxOk 7
      ⟨3427, 3491, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_72 :
    b6r4cz_00_odBoxOk 7
      ⟨3491, 3555, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_73 :
    b6r4cz_00_odBoxOk 7
      ⟨3555, 3619, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_74 :
    b6r4cz_00_odBoxOk 7
      ⟨3619, 3683, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_75 :
    b6r4cz_00_odBoxOk 7
      ⟨3683, 3747, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_76 :
    b6r4cz_00_odBoxOk 7
      ⟨3747, 3811, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_77 :
    b6r4cz_00_odBoxOk 7
      ⟨3811, 3875, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_78 :
    b6r4cz_00_odBoxOk 7
      ⟨3875, 3939, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_79 :
    b6r4cz_00_odBoxOk 7
      ⟨3939, 4003, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_80 :
    b6r4cz_00_odBoxOk 7
      ⟨4003, 4067, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_81 :
    b6r4cz_00_odBoxOk 7
      ⟨4067, 4131, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_82 :
    b6r4cz_00_odBoxOk 7
      ⟨4131, 4195, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_83 :
    b6r4cz_00_odBoxOk 7
      ⟨4195, 4323, 256, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_84 :
    b6r4cz_00_odBoxOk 7
      ⟨4323, 4451, 256, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_85 :
    b6r4cz_00_odBoxOk 7
      ⟨4451, 4579, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_86 :
    b6r4cz_00_odBoxOk 7
      ⟨4579, 4707, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_87 :
    b6r4cz_00_odBoxOk 7
      ⟨4707, 4835, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_88 :
    b6r4cz_00_odBoxOk 7
      ⟨4835, 4963, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_89 :
    b6r4cz_00_odBoxOk 7
      ⟨4963, 5091, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_90 :
    b6r4cz_00_odBoxOk 7
      ⟨5091, 5219, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_91 :
    b6r4cz_00_odBoxOk 7
      ⟨5219, 5347, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_92 :
    b6r4cz_00_odBoxOk 7
      ⟨5347, 5475, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_93 :
    b6r4cz_00_odBoxOk 7
      ⟨5475, 5603, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_94 :
    b6r4cz_00_odBoxOk 7
      ⟨5603, 5731, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_95 :
    b6r4cz_00_odBoxOk 7
      ⟨5731, 5859, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_96 :
    b6r4cz_00_odBoxOk 7
      ⟨5859, 5987, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_97 :
    b6r4cz_00_odBoxOk 7
      ⟨5987, 6115, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_98 :
    b6r4cz_00_odBoxOk 7
      ⟨6115, 6243, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_99 :
    b6r4cz_00_odBoxOk 7
      ⟨6243, 6371, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_100 :
    b6r4cz_00_odBoxOk 7
      ⟨6371, 6499, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_101 :
    b6r4cz_00_odBoxOk 7
      ⟨6499, 6627, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_102 :
    b6r4cz_00_odBoxOk 7
      ⟨6627, 6755, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_103 :
    b6r4cz_00_odBoxOk 7
      ⟨6755, 7011, 256, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_104 :
    b6r4cz_00_odBoxOk 7
      ⟨7011, 7267, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_105 :
    b6r4cz_00_odBoxOk 7
      ⟨7267, 7523, 256, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_106 :
    b6r4cz_00_odBoxOk 7
      ⟨7523, 7779, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_107 :
    b6r4cz_00_odBoxOk 7
      ⟨7779, 8035, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_108 :
    b6r4cz_00_odBoxOk 7
      ⟨8035, 8291, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_109 :
    b6r4cz_00_odBoxOk 7
      ⟨8291, 8547, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_110 :
    b6r4cz_00_odBoxOk 7
      ⟨8547, 8803, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_111 :
    b6r4cz_00_odBoxOk 7
      ⟨8803, 9059, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_112 :
    b6r4cz_00_odBoxOk 7
      ⟨9059, 9315, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_113 :
    b6r4cz_00_odBoxOk 7
      ⟨9315, 9571, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_114 :
    b6r4cz_00_odBoxOk 7
      ⟨9571, 9827, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_115 :
    b6r4cz_00_odBoxOk 7
      ⟨9827, 10083, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_116 :
    b6r4cz_00_odBoxOk 7
      ⟨10083, 10339, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_117 :
    b6r4cz_00_odBoxOk 7
      ⟨10339, 10595, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_118 :
    b6r4cz_00_odBoxOk 7
      ⟨10595, 10851, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_119 :
    b6r4cz_00_odBoxOk 7
      ⟨10851, 11107, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_120 :
    b6r4cz_00_odBoxOk 7
      ⟨11107, 11363, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_121 :
    b6r4cz_00_odBoxOk 7
      ⟨11363, 11875, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_122 :
    b6r4cz_00_odBoxOk 7
      ⟨11875, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 7
      48 1
      2787 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 7
      48 1
      8 1 (b6r4cz_00_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_59 <|
  hr
private theorem b6r4cz_00_od7_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 7
      48 1
      11107 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 7
      48 1
      2787 256 (b6r4cz_00_od7_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_119 <|
  hr
private theorem b6r4cz_00_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 7
      48 1
      11107 256 b6r4cz_00_od7_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od7_122 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4cz_00_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 7
      48 1
      8 1 b6r4cz_00_od7_boxes = true :=
  b6r4cz_00_od7_ok_s0 <|
  b6r4cz_00_od7_ok_s1 <|
  b6r4cz_00_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
