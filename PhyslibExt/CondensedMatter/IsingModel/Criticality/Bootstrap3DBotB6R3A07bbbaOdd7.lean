/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07bbbaCore

/-!
# Mixed Odd Chunk 7 for `[0.517613,0.517656]x[1.398875,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6r3a_07bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_07bbba_od7_0 :
    b6r3a_07bbba_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_1 :
    b6r3a_07bbba_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_2 :
    b6r3a_07bbba_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_3 :
    b6r3a_07bbba_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_4 :
    b6r3a_07bbba_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_5 :
    b6r3a_07bbba_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_6 :
    b6r3a_07bbba_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_7 :
    b6r3a_07bbba_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_8 :
    b6r3a_07bbba_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_9 :
    b6r3a_07bbba_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_10 :
    b6r3a_07bbba_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_11 :
    b6r3a_07bbba_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_12 :
    b6r3a_07bbba_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_13 :
    b6r3a_07bbba_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_14 :
    b6r3a_07bbba_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_15 :
    b6r3a_07bbba_odBoxOk 7
      ⟨279, 280, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_16 :
    b6r3a_07bbba_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_17 :
    b6r3a_07bbba_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_18 :
    b6r3a_07bbba_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_19 :
    b6r3a_07bbba_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_20 :
    b6r3a_07bbba_odBoxOk 7
      ⟨1128, 1129, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_21 :
    b6r3a_07bbba_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_22 :
    b6r3a_07bbba_odBoxOk 7
      ⟨1130, 1131, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_23 :
    b6r3a_07bbba_odBoxOk 7
      ⟨1131, 1132, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_24 :
    b6r3a_07bbba_odBoxOk 7
      ⟨1132, 1133, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_25 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2266, 2267, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_26 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2267, 2268, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_27 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2268, 2269, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_28 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2269, 2270, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_29 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2270, 2271, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_30 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2271, 2273, 256, 40, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_31 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2273, 2275, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_32 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2275, 2277, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_33 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2277, 2279, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_34 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2279, 2283, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_35 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2283, 2287, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_36 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2287, 2291, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_37 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2291, 2295, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_38 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2295, 2299, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_39 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2299, 2307, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_40 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2307, 2315, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_41 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2315, 2323, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_42 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2323, 2331, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_43 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2331, 2339, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_44 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2339, 2347, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_45 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2347, 2363, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_46 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2363, 2379, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_47 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2379, 2395, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_48 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2395, 2411, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_49 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2411, 2427, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_50 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2427, 2443, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_51 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2443, 2459, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_52 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2459, 2475, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_53 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2475, 2491, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_54 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2491, 2523, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_55 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2523, 2555, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_56 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2555, 2587, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_57 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2587, 2619, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_58 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2619, 2651, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_59 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2651, 2683, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_60 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2683, 2715, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_61 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2715, 2747, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_62 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2747, 2779, 256, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_63 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2779, 2811, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_64 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2811, 2843, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_65 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2843, 2875, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_66 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2875, 2907, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_67 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2907, 2939, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_68 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2939, 2971, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_69 :
    b6r3a_07bbba_odBoxOk 7
      ⟨2971, 3003, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_70 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3003, 3067, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_71 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3067, 3131, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_72 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3131, 3195, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_73 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3195, 3259, 256, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_74 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3259, 3323, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_75 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3323, 3387, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_76 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3387, 3451, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_77 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3451, 3515, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_78 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3515, 3579, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_79 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3579, 3643, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_80 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3643, 3707, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_81 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3707, 3771, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_82 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3771, 3835, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_83 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3835, 3899, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_84 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3899, 3963, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_85 :
    b6r3a_07bbba_odBoxOk 7
      ⟨3963, 4027, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_86 :
    b6r3a_07bbba_odBoxOk 7
      ⟨4027, 4091, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_87 :
    b6r3a_07bbba_odBoxOk 7
      ⟨4091, 4155, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_88 :
    b6r3a_07bbba_odBoxOk 7
      ⟨4155, 4219, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_89 :
    b6r3a_07bbba_odBoxOk 7
      ⟨4219, 4283, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_90 :
    b6r3a_07bbba_odBoxOk 7
      ⟨4283, 4347, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_91 :
    b6r3a_07bbba_odBoxOk 7
      ⟨4347, 4411, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_92 :
    b6r3a_07bbba_odBoxOk 7
      ⟨4411, 4475, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_93 :
    b6r3a_07bbba_odBoxOk 7
      ⟨4475, 4539, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_94 :
    b6r3a_07bbba_odBoxOk 7
      ⟨4539, 4603, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_95 :
    b6r3a_07bbba_odBoxOk 7
      ⟨4603, 4667, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_96 :
    b6r3a_07bbba_odBoxOk 7
      ⟨4667, 4731, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_97 :
    b6r3a_07bbba_odBoxOk 7
      ⟨4731, 4795, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_98 :
    b6r3a_07bbba_odBoxOk 7
      ⟨4795, 4923, 256, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_99 :
    b6r3a_07bbba_odBoxOk 7
      ⟨4923, 5051, 256, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_100 :
    b6r3a_07bbba_odBoxOk 7
      ⟨5051, 5179, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_101 :
    b6r3a_07bbba_odBoxOk 7
      ⟨5179, 5307, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_102 :
    b6r3a_07bbba_odBoxOk 7
      ⟨5307, 5435, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_103 :
    b6r3a_07bbba_odBoxOk 7
      ⟨5435, 5563, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_104 :
    b6r3a_07bbba_odBoxOk 7
      ⟨5563, 5691, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_105 :
    b6r3a_07bbba_odBoxOk 7
      ⟨5691, 5819, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_106 :
    b6r3a_07bbba_odBoxOk 7
      ⟨5819, 5947, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_107 :
    b6r3a_07bbba_odBoxOk 7
      ⟨5947, 6075, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_108 :
    b6r3a_07bbba_odBoxOk 7
      ⟨6075, 6203, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_109 :
    b6r3a_07bbba_odBoxOk 7
      ⟨6203, 6331, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_110 :
    b6r3a_07bbba_odBoxOk 7
      ⟨6331, 6459, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_111 :
    b6r3a_07bbba_odBoxOk 7
      ⟨6459, 6587, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_112 :
    b6r3a_07bbba_odBoxOk 7
      ⟨6587, 6715, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_113 :
    b6r3a_07bbba_odBoxOk 7
      ⟨6715, 6843, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_114 :
    b6r3a_07bbba_odBoxOk 7
      ⟨6843, 6971, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_115 :
    b6r3a_07bbba_odBoxOk 7
      ⟨6971, 7099, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_116 :
    b6r3a_07bbba_odBoxOk 7
      ⟨7099, 7227, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_117 :
    b6r3a_07bbba_odBoxOk 7
      ⟨7227, 7483, 256, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_118 :
    b6r3a_07bbba_odBoxOk 7
      ⟨7483, 7739, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_119 :
    b6r3a_07bbba_odBoxOk 7
      ⟨7739, 7995, 256, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_120 :
    b6r3a_07bbba_odBoxOk 7
      ⟨7995, 8251, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_121 :
    b6r3a_07bbba_odBoxOk 7
      ⟨8251, 8507, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_122 :
    b6r3a_07bbba_odBoxOk 7
      ⟨8507, 8763, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_123 :
    b6r3a_07bbba_odBoxOk 7
      ⟨8763, 9019, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_124 :
    b6r3a_07bbba_odBoxOk 7
      ⟨9019, 9275, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_125 :
    b6r3a_07bbba_odBoxOk 7
      ⟨9275, 9531, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_126 :
    b6r3a_07bbba_odBoxOk 7
      ⟨9531, 9787, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_127 :
    b6r3a_07bbba_odBoxOk 7
      ⟨9787, 10043, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_128 :
    b6r3a_07bbba_odBoxOk 7
      ⟨10043, 10299, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_129 :
    b6r3a_07bbba_odBoxOk 7
      ⟨10299, 10555, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_130 :
    b6r3a_07bbba_odBoxOk 7
      ⟨10555, 10811, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_131 :
    b6r3a_07bbba_odBoxOk 7
      ⟨10811, 11067, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_132 :
    b6r3a_07bbba_odBoxOk 7
      ⟨11067, 11323, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_133 :
    b6r3a_07bbba_odBoxOk 7
      ⟨11323, 11579, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_134 :
    b6r3a_07bbba_odBoxOk 7
      ⟨11579, 11835, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_135 :
    b6r3a_07bbba_odBoxOk 7
      ⟨11835, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 7
      48 1
      2683 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 7
      48 1
      8 1 (b6r3a_07bbba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_59 <|
  hr
private theorem b6r3a_07bbba_od7_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 7
      48 1
      7995 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 7
      48 1
      2683 256 (b6r3a_07bbba_od7_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_119 <|
  hr
private theorem b6r3a_07bbba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 7
      48 1
      7995 256 b6r3a_07bbba_od7_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od7_135 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3a_07bbba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 7
      48 1
      8 1 b6r3a_07bbba_od7_boxes = true :=
  b6r3a_07bbba_od7_ok_s0 <|
  b6r3a_07bbba_od7_ok_s1 <|
  b6r3a_07bbba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
