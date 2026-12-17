/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaCore

/-!
# Mixed Odd Chunk 8 for `[0.518312,0.518356]x[1.3965,1.396625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6r1_02bbabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02bbabaa_od8_0 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨72, 73, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_1 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_2 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_3 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_4 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_5 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_6 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_7 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_8 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_9 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨156, 157, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_10 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨157, 158, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_11 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_12 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_13 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_14 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_15 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_16 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_17 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨643, 644, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_18 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_19 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨645, 646, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_20 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨646, 647, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_21 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨1294, 1295, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_22 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨1295, 1296, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_23 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨1296, 1297, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_24 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨1297, 1298, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_25 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2596, 2597, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_26 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2597, 2598, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_27 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2598, 2599, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_28 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2599, 2600, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_29 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2600, 2601, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_30 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2601, 2603, 256, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_31 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2603, 2605, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_32 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2605, 2607, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_33 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2607, 2609, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_34 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2609, 2613, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_35 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2613, 2617, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_36 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2617, 2621, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_37 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2621, 2625, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_38 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2625, 2633, 256, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_39 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2633, 2641, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_40 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2641, 2649, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_41 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2649, 2657, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_42 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2657, 2665, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_43 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2665, 2673, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_44 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2673, 2681, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_45 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2681, 2697, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_46 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2697, 2713, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_47 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2713, 2729, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_48 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2729, 2745, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_49 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2745, 2761, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_50 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2761, 2777, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_51 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2777, 2793, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_52 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2793, 2809, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_53 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2809, 2825, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_54 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2825, 2841, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_55 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2841, 2857, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_56 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2857, 2873, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_57 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2873, 2889, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_58 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2889, 2905, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_59 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2905, 2937, 256, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_60 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2937, 2969, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_61 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨2969, 3001, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_62 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3001, 3033, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_63 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3033, 3065, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_64 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3065, 3097, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_65 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3097, 3129, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_66 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3129, 3161, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_67 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3161, 3193, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_68 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3193, 3225, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_69 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3225, 3257, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_70 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3257, 3289, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_71 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3289, 3321, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_72 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3321, 3353, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_73 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3353, 3385, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_74 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3385, 3417, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_75 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3417, 3449, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_76 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3449, 3481, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_77 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3481, 3513, 256, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_78 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3513, 3545, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_79 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3545, 3577, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_80 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3577, 3609, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_81 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3609, 3641, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_82 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3641, 3673, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_83 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3673, 3705, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_84 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3705, 3737, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_85 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3737, 3801, 256, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_86 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3801, 3865, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_87 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3865, 3929, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_88 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3929, 3993, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_89 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨3993, 4057, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_90 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨4057, 4121, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_91 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨4121, 4185, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_92 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨4185, 4249, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_93 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨4249, 4313, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_94 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨4313, 4377, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_95 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨4377, 4441, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_96 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨4441, 4505, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_97 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨4505, 4569, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_98 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨4569, 4633, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_99 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨4633, 4761, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_100 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨4761, 4889, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_101 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨4889, 5017, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_102 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨5017, 5145, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_103 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨5145, 5273, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_104 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨5273, 5401, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_105 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨5401, 5529, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_106 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨5529, 5657, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_107 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨5657, 5785, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_108 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨5785, 5913, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_109 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨5913, 6041, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_110 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨6041, 6169, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_111 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨6169, 6297, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_112 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨6297, 6553, 256, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_113 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨6553, 6809, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_114 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨6809, 7065, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_115 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨7065, 7321, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_116 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨7321, 7577, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_117 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨7577, 7833, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_118 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨7833, 8089, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_119 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨8089, 8345, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_120 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨8345, 8601, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_121 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨8601, 8857, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_122 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨8857, 9113, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_123 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨9113, 9369, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_124 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨9369, 9625, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_125 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨9625, 9881, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_126 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨9881, 10137, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_127 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨10137, 10649, 256, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_128 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨10649, 11161, 256, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_129 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨11161, 11673, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_130 :
    b6r1_02bbabaa_odBoxOk 8
      ⟨11673, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 8
      48 1
      2937 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 8
      48 1
      9 1 (b6r1_02bbabaa_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_59 <|
  hr
private theorem b6r1_02bbabaa_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 8
      48 1
      8345 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 8
      48 1
      2937 256 (b6r1_02bbabaa_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_119 <|
  hr
private theorem b6r1_02bbabaa_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 8
      48 1
      8345 256 b6r1_02bbabaa_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od8_130 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_02bbabaa_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 8
      48 1
      9 1 b6r1_02bbabaa_od8_boxes = true :=
  b6r1_02bbabaa_od8_ok_s0 <|
  b6r1_02bbabaa_od8_ok_s1 <|
  b6r1_02bbabaa_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
