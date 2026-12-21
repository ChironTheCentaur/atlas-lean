/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP012Core

/-!
# Parent Odd Continuum Chunk 7 for `[5177/10000,324/625]x[559/400,2797/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp012_od7_s0_0 :
    pcp012_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_1 :
    pcp012_odBoxOk 7
      ⟨65, 66, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_2 :
    pcp012_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_3 :
    pcp012_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_4 :
    pcp012_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_5 :
    pcp012_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_6 :
    pcp012_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_7 :
    pcp012_odBoxOk 7
      ⟨137, 138, 16, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_8 :
    pcp012_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_9 :
    pcp012_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_10 :
    pcp012_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_11 :
    pcp012_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_12 :
    pcp012_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_13 :
    pcp012_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_14 :
    pcp012_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_15 :
    pcp012_odBoxOk 7
      ⟨1126, 1127, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_16 :
    pcp012_odBoxOk 7
      ⟨1127, 1128, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_17 :
    pcp012_odBoxOk 7
      ⟨1128, 1129, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_18 :
    pcp012_odBoxOk 7
      ⟨2258, 2259, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_19 :
    pcp012_odBoxOk 7
      ⟨2259, 2260, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_20 :
    pcp012_odBoxOk 7
      ⟨2260, 2261, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_21 :
    pcp012_odBoxOk 7
      ⟨2261, 2262, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_22 :
    pcp012_odBoxOk 7
      ⟨2262, 2263, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_23 :
    pcp012_odBoxOk 7
      ⟨2263, 2265, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_24 :
    pcp012_odBoxOk 7
      ⟨2265, 2267, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_25 :
    pcp012_odBoxOk 7
      ⟨2267, 2271, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_26 :
    pcp012_odBoxOk 7
      ⟨2271, 2275, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_27 :
    pcp012_odBoxOk 7
      ⟨2275, 2279, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_28 :
    pcp012_odBoxOk 7
      ⟨2279, 2287, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_29 :
    pcp012_odBoxOk 7
      ⟨2287, 2295, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_30 :
    pcp012_odBoxOk 7
      ⟨2295, 2303, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_31 :
    pcp012_odBoxOk 7
      ⟨2303, 2311, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_32 :
    pcp012_odBoxOk 7
      ⟨2311, 2327, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_33 :
    pcp012_odBoxOk 7
      ⟨2327, 2343, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_34 :
    pcp012_odBoxOk 7
      ⟨2343, 2359, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_35 :
    pcp012_odBoxOk 7
      ⟨2359, 2375, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_36 :
    pcp012_odBoxOk 7
      ⟨2375, 2391, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_37 :
    pcp012_odBoxOk 7
      ⟨2391, 2423, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_38 :
    pcp012_odBoxOk 7
      ⟨2423, 2455, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_39 :
    pcp012_odBoxOk 7
      ⟨2455, 2487, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_40 :
    pcp012_odBoxOk 7
      ⟨2487, 2519, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_41 :
    pcp012_odBoxOk 7
      ⟨2519, 2551, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_42 :
    pcp012_odBoxOk 7
      ⟨2551, 2583, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_43 :
    pcp012_odBoxOk 7
      ⟨2583, 2615, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_44 :
    pcp012_odBoxOk 7
      ⟨2615, 2679, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_45 :
    pcp012_odBoxOk 7
      ⟨2679, 2743, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_46 :
    pcp012_odBoxOk 7
      ⟨2743, 2807, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_47 :
    pcp012_odBoxOk 7
      ⟨2807, 2871, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_48 :
    pcp012_odBoxOk 7
      ⟨2871, 2935, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_49 :
    pcp012_odBoxOk 7
      ⟨2935, 2999, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_50 :
    pcp012_odBoxOk 7
      ⟨2999, 3063, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_51 :
    pcp012_odBoxOk 7
      ⟨3063, 3127, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_52 :
    pcp012_odBoxOk 7
      ⟨3127, 3191, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_53 :
    pcp012_odBoxOk 7
      ⟨3191, 3255, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_54 :
    pcp012_odBoxOk 7
      ⟨3255, 3383, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_55 :
    pcp012_odBoxOk 7
      ⟨3383, 3511, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_56 :
    pcp012_odBoxOk 7
      ⟨3511, 3639, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_57 :
    pcp012_odBoxOk 7
      ⟨3639, 3767, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_58 :
    pcp012_odBoxOk 7
      ⟨3767, 3895, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_59 :
    pcp012_odBoxOk 7
      ⟨3895, 4023, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_60 :
    pcp012_odBoxOk 7
      ⟨4023, 4151, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_61 :
    pcp012_odBoxOk 7
      ⟨4151, 4279, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_62 :
    pcp012_odBoxOk 7
      ⟨4279, 4407, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_63 :
    pcp012_odBoxOk 7
      ⟨4407, 4535, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_64 :
    pcp012_odBoxOk 7
      ⟨4535, 4663, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_65 :
    pcp012_odBoxOk 7
      ⟨4663, 4791, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_66 :
    pcp012_odBoxOk 7
      ⟨4791, 4919, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_67 :
    pcp012_odBoxOk 7
      ⟨4919, 5047, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_68 :
    pcp012_odBoxOk 7
      ⟨5047, 5175, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_69 :
    pcp012_odBoxOk 7
      ⟨5175, 5431, 256, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_70 :
    pcp012_odBoxOk 7
      ⟨5431, 5687, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_71 :
    pcp012_odBoxOk 7
      ⟨5687, 5943, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_72 :
    pcp012_odBoxOk 7
      ⟨5943, 6199, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_73 :
    pcp012_odBoxOk 7
      ⟨6199, 6455, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_74 :
    pcp012_odBoxOk 7
      ⟨6455, 6711, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_75 :
    pcp012_odBoxOk 7
      ⟨6711, 6967, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_76 :
    pcp012_odBoxOk 7
      ⟨6967, 7223, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_77 :
    pcp012_odBoxOk 7
      ⟨7223, 7479, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_78 :
    pcp012_odBoxOk 7
      ⟨7479, 7735, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_79 :
    pcp012_odBoxOk 7
      ⟨7735, 7991, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_80 :
    pcp012_odBoxOk 7
      ⟨7991, 8247, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_81 :
    pcp012_odBoxOk 7
      ⟨8247, 8759, 256, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_82 :
    pcp012_odBoxOk 7
      ⟨8759, 9271, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_83 :
    pcp012_odBoxOk 7
      ⟨9271, 9783, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_84 :
    pcp012_odBoxOk 7
      ⟨9783, 10295, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_85 :
    pcp012_odBoxOk 7
      ⟨10295, 10807, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_86 :
    pcp012_odBoxOk 7
      ⟨10807, 11319, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_87 :
    pcp012_odBoxOk 7
      ⟨22638, 23607, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od7_s0_88 :
    pcp012_odBoxOk 7
      ⟨23607, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp012_od7_s0_boxes_c0 : List OddFastBox :=
  [⟨64, 65, 8, 40, 11, 1, true⟩, ⟨65, 66, 8, 40, 11, 1, true⟩, ⟨132, 133, 16, 40, 8, 1, true⟩,
   ⟨133, 134, 16, 40, 8, 1, true⟩, ⟨134, 135, 16, 40, 8, 1, true⟩, ⟨135, 136, 16, 40, 9, 1, true⟩,
   ⟨136, 137, 16, 40, 10, 1, false⟩, ⟨137, 138, 16, 40, 13, 1, false⟩,
   ⟨276, 277, 32, 40, 9, 1, false⟩, ⟨277, 278, 32, 40, 10, 1, false⟩,
   ⟨278, 279, 32, 40, 10, 1, false⟩, ⟨279, 280, 32, 40, 11, 1, false⟩,
   ⟨560, 561, 64, 40, 10, 1, false⟩, ⟨561, 562, 64, 40, 11, 1, false⟩,
   ⟨562, 563, 64, 40, 12, 1, false⟩, ⟨1126, 1127, 128, 40, 11, 1, false⟩,
   ⟨1127, 1128, 128, 40, 12, 1, false⟩, ⟨1128, 1129, 128, 40, 13, 1, false⟩,
   ⟨2258, 2259, 256, 46, 13, 1, false⟩, ⟨2259, 2260, 256, 46, 13, 1, false⟩,
   ⟨2260, 2261, 256, 46, 14, 1, false⟩, ⟨2261, 2262, 256, 46, 14, 1, false⟩,
   ⟨2262, 2263, 256, 46, 13, 1, false⟩, ⟨2263, 2265, 256, 40, 14, 1, false⟩,
   ⟨2265, 2267, 256, 40, 12, 1, false⟩, ⟨2267, 2271, 256, 40, 13, 1, false⟩,
   ⟨2271, 2275, 256, 40, 11, 1, false⟩, ⟨2275, 2279, 256, 40, 10, 1, false⟩,
   ⟨2279, 2287, 256, 40, 12, 1, false⟩, ⟨2287, 2295, 256, 40, 10, 1, false⟩,
   ⟨2295, 2303, 256, 40, 9, 1, false⟩, ⟨2303, 2311, 256, 40, 9, 1, false⟩,
   ⟨2311, 2327, 256, 39, 10, 1, false⟩, ⟨2327, 2343, 256, 39, 9, 1, false⟩,
   ⟨2343, 2359, 256, 39, 8, 1, false⟩, ⟨2359, 2375, 256, 39, 8, 1, false⟩,
   ⟨2375, 2391, 256, 39, 7, 1, false⟩, ⟨2391, 2423, 256, 39, 9, 1, false⟩,
   ⟨2423, 2455, 256, 39, 8, 1, false⟩, ⟨2455, 2487, 256, 39, 7, 1, false⟩,
   ⟨2487, 2519, 256, 39, 7, 1, false⟩, ⟨2519, 2551, 256, 39, 7, 1, false⟩,
   ⟨2551, 2583, 256, 39, 6, 1, false⟩, ⟨2583, 2615, 256, 38, 6, 1, false⟩,
   ⟨2615, 2679, 256, 38, 8, 1, false⟩, ⟨2679, 2743, 256, 38, 7, 1, false⟩,
   ⟨2743, 2807, 256, 38, 7, 1, false⟩, ⟨2807, 2871, 256, 38, 6, 1, false⟩,
   ⟨2871, 2935, 256, 37, 6, 1, false⟩, ⟨2935, 2999, 256, 37, 6, 1, false⟩,
   ⟨2999, 3063, 256, 37, 5, 1, false⟩, ⟨3063, 3127, 256, 37, 5, 1, false⟩,
   ⟨3127, 3191, 256, 36, 6, 0, false⟩, ⟨3191, 3255, 256, 36, 6, 0, false⟩,
   ⟨3255, 3383, 256, 36, 8, 1, false⟩, ⟨3383, 3511, 256, 35, 7, 1, false⟩,
   ⟨3511, 3639, 256, 35, 6, 1, false⟩, ⟨3639, 3767, 256, 34, 6, 0, false⟩,
   ⟨3767, 3895, 256, 34, 6, 0, false⟩, ⟨3895, 4023, 256, 33, 5, 0, false⟩]
def pcp012_od7_s0_boxes_c1 : List OddFastBox :=
  [⟨4023, 4151, 256, 33, 5, 0, false⟩, ⟨4151, 4279, 256, 32, 5, 0, false⟩,
   ⟨4279, 4407, 256, 32, 5, 0, false⟩, ⟨4407, 4535, 256, 31, 5, 0, false⟩,
   ⟨4535, 4663, 256, 31, 5, 0, false⟩, ⟨4663, 4791, 256, 30, 4, 0, false⟩,
   ⟨4791, 4919, 256, 30, 4, 0, false⟩, ⟨4919, 5047, 256, 29, 4, 0, false⟩,
   ⟨5047, 5175, 256, 29, 4, 0, false⟩, ⟨5175, 5431, 256, 28, 7, 1, false⟩,
   ⟨5431, 5687, 256, 27, 6, 0, false⟩, ⟨5687, 5943, 256, 26, 5, 0, false⟩,
   ⟨5943, 6199, 256, 25, 5, 0, false⟩, ⟨6199, 6455, 256, 24, 5, 0, false⟩,
   ⟨6455, 6711, 256, 23, 5, 0, false⟩, ⟨6711, 6967, 256, 22, 4, 0, false⟩,
   ⟨6967, 7223, 256, 21, 4, 0, false⟩, ⟨7223, 7479, 256, 20, 4, 0, false⟩,
   ⟨7479, 7735, 256, 19, 4, 0, false⟩, ⟨7735, 7991, 256, 18, 4, 0, false⟩,
   ⟨7991, 8247, 256, 17, 4, 0, false⟩, ⟨8247, 8759, 256, 16, 7, 0, false⟩,
   ⟨8759, 9271, 256, 14, 5, 0, false⟩, ⟨9271, 9783, 256, 12, 5, 0, false⟩,
   ⟨9783, 10295, 256, 10, 5, 0, false⟩, ⟨10295, 10807, 256, 8, 5, 0, false⟩,
   ⟨10807, 11319, 256, 6, 4, 0, false⟩, ⟨22638, 23607, 512, 4, 3, 0, false⟩,
   ⟨23607, 24576, 512, 2, 2, 0, false⟩]
def pcp012_od7_s0_boxes : List OddFastBox :=
  pcp012_od7_s0_boxes_c0 ++ pcp012_od7_s0_boxes_c1
private theorem pcp012_od7_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 7 48 1 24576 512
      4023 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 7 48 1 24576 512
      64 8 (pcp012_od7_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_59 <|
  hr
private theorem pcp012_od7_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 7 48 1 24576 512
      4023 256 pcp012_od7_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od7_s0_88 <|
  checkOddSegFast_nil (by decide)
theorem pcp012_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 7 48 1 24576 512
      64 8 pcp012_od7_s0_boxes = true :=
  pcp012_od7_s0_ok_s0 <|
  pcp012_od7_s0_ok_last

theorem pcp012_od7_s0 :
    OnRect 5177 5184 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 7
        64 8 24576 512) :=
  pcp012_oddSeg 7 64 8 (by decide) 24576 512 (by decide)
    pcp012_od7_s0_boxes rfl pcp012_od7_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
