/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5CY00Core

/-!
# Mixed Odd Chunk 8 for `[0.51735,0.5177]x[1.3991,1.3992]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6r5cy_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5cy_00_od8_0 :
    b6r5cy_00_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_1 :
    b6r5cy_00_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_2 :
    b6r5cy_00_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_3 :
    b6r5cy_00_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_4 :
    b6r5cy_00_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_5 :
    b6r5cy_00_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_6 :
    b6r5cy_00_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_7 :
    b6r5cy_00_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_8 :
    b6r5cy_00_odBoxOk 8
      ⟨154, 155, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_9 :
    b6r5cy_00_odBoxOk 8
      ⟨155, 156, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_10 :
    b6r5cy_00_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_11 :
    b6r5cy_00_odBoxOk 8
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_12 :
    b6r5cy_00_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_13 :
    b6r5cy_00_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_14 :
    b6r5cy_00_odBoxOk 8
      ⟨316, 317, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_15 :
    b6r5cy_00_odBoxOk 8
      ⟨317, 318, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_16 :
    b6r5cy_00_odBoxOk 8
      ⟨318, 319, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_17 :
    b6r5cy_00_odBoxOk 8
      ⟨319, 320, 32, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_18 :
    b6r5cy_00_odBoxOk 8
      ⟨640, 641, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_19 :
    b6r5cy_00_odBoxOk 8
      ⟨641, 642, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_20 :
    b6r5cy_00_odBoxOk 8
      ⟨642, 643, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_21 :
    b6r5cy_00_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_22 :
    b6r5cy_00_odBoxOk 8
      ⟨644, 645, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_23 :
    b6r5cy_00_odBoxOk 8
      ⟨1290, 1291, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_24 :
    b6r5cy_00_odBoxOk 8
      ⟨1291, 1292, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_25 :
    b6r5cy_00_odBoxOk 8
      ⟨1292, 1293, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_26 :
    b6r5cy_00_odBoxOk 8
      ⟨1293, 1294, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_27 :
    b6r5cy_00_odBoxOk 8
      ⟨1294, 1295, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_28 :
    b6r5cy_00_odBoxOk 8
      ⟨1295, 1296, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_29 :
    b6r5cy_00_odBoxOk 8
      ⟨1296, 1297, 128, 38, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_30 :
    b6r5cy_00_odBoxOk 8
      ⟨2594, 2595, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_31 :
    b6r5cy_00_odBoxOk 8
      ⟨2595, 2596, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_32 :
    b6r5cy_00_odBoxOk 8
      ⟨2596, 2597, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_33 :
    b6r5cy_00_odBoxOk 8
      ⟨2597, 2599, 256, 38, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_34 :
    b6r5cy_00_odBoxOk 8
      ⟨2599, 2601, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_35 :
    b6r5cy_00_odBoxOk 8
      ⟨2601, 2603, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_36 :
    b6r5cy_00_odBoxOk 8
      ⟨2603, 2605, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_37 :
    b6r5cy_00_odBoxOk 8
      ⟨2605, 2607, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_38 :
    b6r5cy_00_odBoxOk 8
      ⟨2607, 2609, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_39 :
    b6r5cy_00_odBoxOk 8
      ⟨2609, 2613, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_40 :
    b6r5cy_00_odBoxOk 8
      ⟨2613, 2617, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_41 :
    b6r5cy_00_odBoxOk 8
      ⟨2617, 2621, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_42 :
    b6r5cy_00_odBoxOk 8
      ⟨2621, 2625, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_43 :
    b6r5cy_00_odBoxOk 8
      ⟨2625, 2629, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_44 :
    b6r5cy_00_odBoxOk 8
      ⟨2629, 2633, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_45 :
    b6r5cy_00_odBoxOk 8
      ⟨2633, 2637, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_46 :
    b6r5cy_00_odBoxOk 8
      ⟨2637, 2645, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_47 :
    b6r5cy_00_odBoxOk 8
      ⟨2645, 2653, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_48 :
    b6r5cy_00_odBoxOk 8
      ⟨2653, 2661, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_49 :
    b6r5cy_00_odBoxOk 8
      ⟨2661, 2669, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_50 :
    b6r5cy_00_odBoxOk 8
      ⟨2669, 2677, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_51 :
    b6r5cy_00_odBoxOk 8
      ⟨2677, 2685, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_52 :
    b6r5cy_00_odBoxOk 8
      ⟨2685, 2693, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_53 :
    b6r5cy_00_odBoxOk 8
      ⟨2693, 2701, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_54 :
    b6r5cy_00_odBoxOk 8
      ⟨2701, 2709, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_55 :
    b6r5cy_00_odBoxOk 8
      ⟨2709, 2717, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_56 :
    b6r5cy_00_odBoxOk 8
      ⟨2717, 2725, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_57 :
    b6r5cy_00_odBoxOk 8
      ⟨2725, 2741, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_58 :
    b6r5cy_00_odBoxOk 8
      ⟨2741, 2757, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_59 :
    b6r5cy_00_odBoxOk 8
      ⟨2757, 2773, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_60 :
    b6r5cy_00_odBoxOk 8
      ⟨2773, 2789, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_61 :
    b6r5cy_00_odBoxOk 8
      ⟨2789, 2805, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_62 :
    b6r5cy_00_odBoxOk 8
      ⟨2805, 2821, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_63 :
    b6r5cy_00_odBoxOk 8
      ⟨2821, 2837, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_64 :
    b6r5cy_00_odBoxOk 8
      ⟨2837, 2853, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_65 :
    b6r5cy_00_odBoxOk 8
      ⟨2853, 2869, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_66 :
    b6r5cy_00_odBoxOk 8
      ⟨2869, 2885, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_67 :
    b6r5cy_00_odBoxOk 8
      ⟨2885, 2901, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_68 :
    b6r5cy_00_odBoxOk 8
      ⟨2901, 2917, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_69 :
    b6r5cy_00_odBoxOk 8
      ⟨2917, 2933, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_70 :
    b6r5cy_00_odBoxOk 8
      ⟨2933, 2949, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_71 :
    b6r5cy_00_odBoxOk 8
      ⟨2949, 2965, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_72 :
    b6r5cy_00_odBoxOk 8
      ⟨2965, 2981, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_73 :
    b6r5cy_00_odBoxOk 8
      ⟨2981, 2997, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_74 :
    b6r5cy_00_odBoxOk 8
      ⟨2997, 3013, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_75 :
    b6r5cy_00_odBoxOk 8
      ⟨3013, 3029, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_76 :
    b6r5cy_00_odBoxOk 8
      ⟨3029, 3045, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_77 :
    b6r5cy_00_odBoxOk 8
      ⟨3045, 3061, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_78 :
    b6r5cy_00_odBoxOk 8
      ⟨3061, 3077, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_79 :
    b6r5cy_00_odBoxOk 8
      ⟨3077, 3093, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_80 :
    b6r5cy_00_odBoxOk 8
      ⟨3093, 3109, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_81 :
    b6r5cy_00_odBoxOk 8
      ⟨3109, 3125, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_82 :
    b6r5cy_00_odBoxOk 8
      ⟨3125, 3141, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_83 :
    b6r5cy_00_odBoxOk 8
      ⟨3141, 3173, 256, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_84 :
    b6r5cy_00_odBoxOk 8
      ⟨3173, 3205, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_85 :
    b6r5cy_00_odBoxOk 8
      ⟨3205, 3237, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_86 :
    b6r5cy_00_odBoxOk 8
      ⟨3237, 3269, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_87 :
    b6r5cy_00_odBoxOk 8
      ⟨3269, 3301, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_88 :
    b6r5cy_00_odBoxOk 8
      ⟨3301, 3333, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_89 :
    b6r5cy_00_odBoxOk 8
      ⟨3333, 3365, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_90 :
    b6r5cy_00_odBoxOk 8
      ⟨3365, 3397, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_91 :
    b6r5cy_00_odBoxOk 8
      ⟨3397, 3429, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_92 :
    b6r5cy_00_odBoxOk 8
      ⟨3429, 3461, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_93 :
    b6r5cy_00_odBoxOk 8
      ⟨3461, 3493, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_94 :
    b6r5cy_00_odBoxOk 8
      ⟨3493, 3525, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_95 :
    b6r5cy_00_odBoxOk 8
      ⟨3525, 3557, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_96 :
    b6r5cy_00_odBoxOk 8
      ⟨3557, 3589, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_97 :
    b6r5cy_00_odBoxOk 8
      ⟨3589, 3621, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_98 :
    b6r5cy_00_odBoxOk 8
      ⟨3621, 3653, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_99 :
    b6r5cy_00_odBoxOk 8
      ⟨3653, 3685, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_100 :
    b6r5cy_00_odBoxOk 8
      ⟨3685, 3749, 256, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_101 :
    b6r5cy_00_odBoxOk 8
      ⟨3749, 3813, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_102 :
    b6r5cy_00_odBoxOk 8
      ⟨3813, 3877, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_103 :
    b6r5cy_00_odBoxOk 8
      ⟨3877, 3941, 256, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_104 :
    b6r5cy_00_odBoxOk 8
      ⟨3941, 4005, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_105 :
    b6r5cy_00_odBoxOk 8
      ⟨4005, 4069, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_106 :
    b6r5cy_00_odBoxOk 8
      ⟨4069, 4133, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_107 :
    b6r5cy_00_odBoxOk 8
      ⟨4133, 4197, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_108 :
    b6r5cy_00_odBoxOk 8
      ⟨4197, 4261, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_109 :
    b6r5cy_00_odBoxOk 8
      ⟨4261, 4325, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_110 :
    b6r5cy_00_odBoxOk 8
      ⟨4325, 4389, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_111 :
    b6r5cy_00_odBoxOk 8
      ⟨4389, 4453, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_112 :
    b6r5cy_00_odBoxOk 8
      ⟨4453, 4517, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_113 :
    b6r5cy_00_odBoxOk 8
      ⟨4517, 4581, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_114 :
    b6r5cy_00_odBoxOk 8
      ⟨4581, 4709, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_115 :
    b6r5cy_00_odBoxOk 8
      ⟨4709, 4837, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_116 :
    b6r5cy_00_odBoxOk 8
      ⟨4837, 4965, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_117 :
    b6r5cy_00_odBoxOk 8
      ⟨4965, 5093, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_118 :
    b6r5cy_00_odBoxOk 8
      ⟨5093, 5221, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_119 :
    b6r5cy_00_odBoxOk 8
      ⟨5221, 5349, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_120 :
    b6r5cy_00_odBoxOk 8
      ⟨5349, 5477, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_121 :
    b6r5cy_00_odBoxOk 8
      ⟨5477, 5605, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_122 :
    b6r5cy_00_odBoxOk 8
      ⟨5605, 5733, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_123 :
    b6r5cy_00_odBoxOk 8
      ⟨5733, 5861, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_124 :
    b6r5cy_00_odBoxOk 8
      ⟨5861, 5989, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_125 :
    b6r5cy_00_odBoxOk 8
      ⟨5989, 6117, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_126 :
    b6r5cy_00_odBoxOk 8
      ⟨6117, 6245, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_127 :
    b6r5cy_00_odBoxOk 8
      ⟨6245, 6373, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_128 :
    b6r5cy_00_odBoxOk 8
      ⟨6373, 6501, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_129 :
    b6r5cy_00_odBoxOk 8
      ⟨6501, 6757, 256, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_130 :
    b6r5cy_00_odBoxOk 8
      ⟨6757, 7013, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_131 :
    b6r5cy_00_odBoxOk 8
      ⟨7013, 7269, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_132 :
    b6r5cy_00_odBoxOk 8
      ⟨7269, 7525, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_133 :
    b6r5cy_00_odBoxOk 8
      ⟨7525, 7781, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_134 :
    b6r5cy_00_odBoxOk 8
      ⟨7781, 8037, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_135 :
    b6r5cy_00_odBoxOk 8
      ⟨8037, 8293, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_136 :
    b6r5cy_00_odBoxOk 8
      ⟨8293, 8549, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_137 :
    b6r5cy_00_odBoxOk 8
      ⟨8549, 8805, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_138 :
    b6r5cy_00_odBoxOk 8
      ⟨8805, 9061, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_139 :
    b6r5cy_00_odBoxOk 8
      ⟨9061, 9317, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_140 :
    b6r5cy_00_odBoxOk 8
      ⟨9317, 9573, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_141 :
    b6r5cy_00_odBoxOk 8
      ⟨9573, 9829, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_142 :
    b6r5cy_00_odBoxOk 8
      ⟨9829, 10085, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_143 :
    b6r5cy_00_odBoxOk 8
      ⟨10085, 10341, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_144 :
    b6r5cy_00_odBoxOk 8
      ⟨10341, 10597, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_145 :
    b6r5cy_00_odBoxOk 8
      ⟨10597, 10853, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_146 :
    b6r5cy_00_odBoxOk 8
      ⟨10853, 11365, 256, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_147 :
    b6r5cy_00_odBoxOk 8
      ⟨22730, 23653, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_148 :
    b6r5cy_00_odBoxOk 8
      ⟨23653, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cy_00_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 8
      48 1
      2773 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 8
      48 1
      9 1 (b6r5cy_00_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_59 <|
  hr
private theorem b6r5cy_00_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 8
      48 1
      5349 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 8
      48 1
      2773 256 (b6r5cy_00_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_119 <|
  hr
private theorem b6r5cy_00_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 8
      48 1
      5349 256 b6r5cy_00_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cy_00_od8_148 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r5cy_00_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cy_00_pPos b6r5cy_00_pNeg b6r5cy_00_pPosCol b6r5cy_00_pNegCol
      10347 10354 27982 27984 20000 8
      48 1
      9 1 b6r5cy_00_od8_boxes = true :=
  b6r5cy_00_od8_ok_s0 <|
  b6r5cy_00_od8_ok_s1 <|
  b6r5cy_00_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
