/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00bCore

/-!
# Mixed Odd Chunk 4 for `[0.512,0.5135]x[1.355625,1.3575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7bbsl_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00b_od4_0 :
    m7bbsl_00b_odBoxOk 4
      ⟨40, 41, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_1 :
    m7bbsl_00b_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_2 :
    m7bbsl_00b_odBoxOk 4
      ⟨42, 43, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_3 :
    m7bbsl_00b_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_4 :
    m7bbsl_00b_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_5 :
    m7bbsl_00b_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_6 :
    m7bbsl_00b_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_7 :
    m7bbsl_00b_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_8 :
    m7bbsl_00b_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_9 :
    m7bbsl_00b_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_10 :
    m7bbsl_00b_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_11 :
    m7bbsl_00b_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_12 :
    m7bbsl_00b_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_13 :
    m7bbsl_00b_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_14 :
    m7bbsl_00b_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_15 :
    m7bbsl_00b_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_16 :
    m7bbsl_00b_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_17 :
    m7bbsl_00b_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_18 :
    m7bbsl_00b_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_19 :
    m7bbsl_00b_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_20 :
    m7bbsl_00b_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_21 :
    m7bbsl_00b_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_22 :
    m7bbsl_00b_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_23 :
    m7bbsl_00b_odBoxOk 4
      ⟨391, 392, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_24 :
    m7bbsl_00b_odBoxOk 4
      ⟨392, 393, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_25 :
    m7bbsl_00b_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_26 :
    m7bbsl_00b_odBoxOk 4
      ⟨394, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_27 :
    m7bbsl_00b_odBoxOk 4
      ⟨395, 396, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_28 :
    m7bbsl_00b_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_29 :
    m7bbsl_00b_odBoxOk 4
      ⟨397, 399, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_30 :
    m7bbsl_00b_odBoxOk 4
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_31 :
    m7bbsl_00b_odBoxOk 4
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_32 :
    m7bbsl_00b_odBoxOk 4
      ⟨403, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_33 :
    m7bbsl_00b_odBoxOk 4
      ⟨405, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_34 :
    m7bbsl_00b_odBoxOk 4
      ⟨407, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_35 :
    m7bbsl_00b_odBoxOk 4
      ⟨409, 413, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_36 :
    m7bbsl_00b_odBoxOk 4
      ⟨413, 417, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_37 :
    m7bbsl_00b_odBoxOk 4
      ⟨417, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_38 :
    m7bbsl_00b_odBoxOk 4
      ⟨421, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_39 :
    m7bbsl_00b_odBoxOk 4
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_40 :
    m7bbsl_00b_odBoxOk 4
      ⟨429, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_41 :
    m7bbsl_00b_odBoxOk 4
      ⟨433, 437, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_42 :
    m7bbsl_00b_odBoxOk 4
      ⟨437, 441, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_43 :
    m7bbsl_00b_odBoxOk 4
      ⟨441, 445, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_44 :
    m7bbsl_00b_odBoxOk 4
      ⟨445, 449, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_45 :
    m7bbsl_00b_odBoxOk 4
      ⟨449, 453, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_46 :
    m7bbsl_00b_odBoxOk 4
      ⟨453, 457, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_47 :
    m7bbsl_00b_odBoxOk 4
      ⟨457, 461, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_48 :
    m7bbsl_00b_odBoxOk 4
      ⟨461, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_49 :
    m7bbsl_00b_odBoxOk 4
      ⟨469, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_50 :
    m7bbsl_00b_odBoxOk 4
      ⟨477, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_51 :
    m7bbsl_00b_odBoxOk 4
      ⟨485, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_52 :
    m7bbsl_00b_odBoxOk 4
      ⟨493, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_53 :
    m7bbsl_00b_odBoxOk 4
      ⟨501, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_54 :
    m7bbsl_00b_odBoxOk 4
      ⟨509, 517, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_55 :
    m7bbsl_00b_odBoxOk 4
      ⟨517, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_56 :
    m7bbsl_00b_odBoxOk 4
      ⟨525, 533, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_57 :
    m7bbsl_00b_odBoxOk 4
      ⟨533, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_58 :
    m7bbsl_00b_odBoxOk 4
      ⟨541, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_59 :
    m7bbsl_00b_odBoxOk 4
      ⟨549, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_60 :
    m7bbsl_00b_odBoxOk 4
      ⟨557, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_61 :
    m7bbsl_00b_odBoxOk 4
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_62 :
    m7bbsl_00b_odBoxOk 4
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_63 :
    m7bbsl_00b_odBoxOk 4
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_64 :
    m7bbsl_00b_odBoxOk 4
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_65 :
    m7bbsl_00b_odBoxOk 4
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_66 :
    m7bbsl_00b_odBoxOk 4
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_67 :
    m7bbsl_00b_odBoxOk 4
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_68 :
    m7bbsl_00b_odBoxOk 4
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_69 :
    m7bbsl_00b_odBoxOk 4
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_70 :
    m7bbsl_00b_odBoxOk 4
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_71 :
    m7bbsl_00b_odBoxOk 4
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_72 :
    m7bbsl_00b_odBoxOk 4
      ⟨653, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_73 :
    m7bbsl_00b_odBoxOk 4
      ⟨661, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_74 :
    m7bbsl_00b_odBoxOk 4
      ⟨669, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_75 :
    m7bbsl_00b_odBoxOk 4
      ⟨677, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_76 :
    m7bbsl_00b_odBoxOk 4
      ⟨685, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_77 :
    m7bbsl_00b_odBoxOk 4
      ⟨693, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_78 :
    m7bbsl_00b_odBoxOk 4
      ⟨701, 709, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_79 :
    m7bbsl_00b_odBoxOk 4
      ⟨709, 717, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_80 :
    m7bbsl_00b_odBoxOk 4
      ⟨717, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_81 :
    m7bbsl_00b_odBoxOk 4
      ⟨725, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_82 :
    m7bbsl_00b_odBoxOk 4
      ⟨733, 741, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_83 :
    m7bbsl_00b_odBoxOk 4
      ⟨741, 749, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_84 :
    m7bbsl_00b_odBoxOk 4
      ⟨749, 757, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_85 :
    m7bbsl_00b_odBoxOk 4
      ⟨757, 765, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_86 :
    m7bbsl_00b_odBoxOk 4
      ⟨765, 773, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_87 :
    m7bbsl_00b_odBoxOk 4
      ⟨773, 781, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_88 :
    m7bbsl_00b_odBoxOk 4
      ⟨781, 789, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_89 :
    m7bbsl_00b_odBoxOk 4
      ⟨789, 797, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_90 :
    m7bbsl_00b_odBoxOk 4
      ⟨797, 805, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_91 :
    m7bbsl_00b_odBoxOk 4
      ⟨805, 813, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_92 :
    m7bbsl_00b_odBoxOk 4
      ⟨813, 829, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_93 :
    m7bbsl_00b_odBoxOk 4
      ⟨829, 845, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_94 :
    m7bbsl_00b_odBoxOk 4
      ⟨845, 861, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_95 :
    m7bbsl_00b_odBoxOk 4
      ⟨861, 877, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_96 :
    m7bbsl_00b_odBoxOk 4
      ⟨877, 893, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_97 :
    m7bbsl_00b_odBoxOk 4
      ⟨893, 909, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_98 :
    m7bbsl_00b_odBoxOk 4
      ⟨909, 925, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_99 :
    m7bbsl_00b_odBoxOk 4
      ⟨925, 941, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_100 :
    m7bbsl_00b_odBoxOk 4
      ⟨941, 957, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_101 :
    m7bbsl_00b_odBoxOk 4
      ⟨957, 973, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_102 :
    m7bbsl_00b_odBoxOk 4
      ⟨973, 989, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_103 :
    m7bbsl_00b_odBoxOk 4
      ⟨989, 1005, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_104 :
    m7bbsl_00b_odBoxOk 4
      ⟨1005, 1021, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_105 :
    m7bbsl_00b_odBoxOk 4
      ⟨1021, 1037, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_106 :
    m7bbsl_00b_odBoxOk 4
      ⟨1037, 1053, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_107 :
    m7bbsl_00b_odBoxOk 4
      ⟨1053, 1069, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_108 :
    m7bbsl_00b_odBoxOk 4
      ⟨1069, 1085, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_109 :
    m7bbsl_00b_odBoxOk 4
      ⟨1085, 1117, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_110 :
    m7bbsl_00b_odBoxOk 4
      ⟨1117, 1149, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_111 :
    m7bbsl_00b_odBoxOk 4
      ⟨1149, 1181, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_112 :
    m7bbsl_00b_odBoxOk 4
      ⟨1181, 1213, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_113 :
    m7bbsl_00b_odBoxOk 4
      ⟨1213, 1245, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_114 :
    m7bbsl_00b_odBoxOk 4
      ⟨1245, 1277, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_115 :
    m7bbsl_00b_odBoxOk 4
      ⟨1277, 1309, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_116 :
    m7bbsl_00b_odBoxOk 4
      ⟨1309, 1341, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_117 :
    m7bbsl_00b_odBoxOk 4
      ⟨1341, 1373, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_118 :
    m7bbsl_00b_odBoxOk 4
      ⟨1373, 1405, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_119 :
    m7bbsl_00b_odBoxOk 4
      ⟨1405, 1437, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_120 :
    m7bbsl_00b_odBoxOk 4
      ⟨1437, 1469, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_121 :
    m7bbsl_00b_odBoxOk 4
      ⟨1469, 1501, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_122 :
    m7bbsl_00b_odBoxOk 4
      ⟨1501, 1533, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_123 :
    m7bbsl_00b_odBoxOk 4
      ⟨1533, 1565, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_124 :
    m7bbsl_00b_odBoxOk 4
      ⟨1565, 1597, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_125 :
    m7bbsl_00b_odBoxOk 4
      ⟨1597, 1629, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_126 :
    m7bbsl_00b_odBoxOk 4
      ⟨1629, 1693, 64, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_127 :
    m7bbsl_00b_odBoxOk 4
      ⟨1693, 1757, 64, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_128 :
    m7bbsl_00b_odBoxOk 4
      ⟨1757, 1821, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_129 :
    m7bbsl_00b_odBoxOk 4
      ⟨1821, 1885, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_130 :
    m7bbsl_00b_odBoxOk 4
      ⟨1885, 1949, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_131 :
    m7bbsl_00b_odBoxOk 4
      ⟨1949, 2013, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_132 :
    m7bbsl_00b_odBoxOk 4
      ⟨2013, 2077, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_133 :
    m7bbsl_00b_odBoxOk 4
      ⟨2077, 2141, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_134 :
    m7bbsl_00b_odBoxOk 4
      ⟨2141, 2205, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_135 :
    m7bbsl_00b_odBoxOk 4
      ⟨2205, 2269, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_136 :
    m7bbsl_00b_odBoxOk 4
      ⟨2269, 2333, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_137 :
    m7bbsl_00b_odBoxOk 4
      ⟨2333, 2397, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_138 :
    m7bbsl_00b_odBoxOk 4
      ⟨2397, 2461, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_139 :
    m7bbsl_00b_odBoxOk 4
      ⟨2461, 2525, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_140 :
    m7bbsl_00b_odBoxOk 4
      ⟨2525, 2589, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_141 :
    m7bbsl_00b_odBoxOk 4
      ⟨2589, 2653, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_142 :
    m7bbsl_00b_odBoxOk 4
      ⟨2653, 2717, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_143 :
    m7bbsl_00b_odBoxOk 4
      ⟨2717, 2845, 64, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_144 :
    m7bbsl_00b_odBoxOk 4
      ⟨5690, 5917, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_145 :
    m7bbsl_00b_odBoxOk 4
      ⟨5917, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_pPos m7bbsl_00b_pNeg m7bbsl_00b_pPosCol m7bbsl_00b_pNegCol
      4096 4108 10845 10860 8000 4
      48 1
      557 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_pPos m7bbsl_00b_pNeg m7bbsl_00b_pPosCol m7bbsl_00b_pNegCol
      4096 4108 10845 10860 8000 4
      48 1
      5 1 (m7bbsl_00b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_59 <|
  hr
private theorem m7bbsl_00b_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_pPos m7bbsl_00b_pNeg m7bbsl_00b_pPosCol m7bbsl_00b_pNegCol
      4096 4108 10845 10860 8000 4
      48 1
      1437 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_pPos m7bbsl_00b_pNeg m7bbsl_00b_pPosCol m7bbsl_00b_pNegCol
      4096 4108 10845 10860 8000 4
      48 1
      557 64 (m7bbsl_00b_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_119 <|
  hr
private theorem m7bbsl_00b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_pPos m7bbsl_00b_pNeg m7bbsl_00b_pPosCol m7bbsl_00b_pNegCol
      4096 4108 10845 10860 8000 4
      48 1
      1437 64 m7bbsl_00b_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od4_145 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbsl_00b_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_pPos m7bbsl_00b_pNeg m7bbsl_00b_pPosCol m7bbsl_00b_pNegCol
      4096 4108 10845 10860 8000 4
      48 1
      5 1 m7bbsl_00b_od4_boxes = true :=
  m7bbsl_00b_od4_ok_s0 <|
  m7bbsl_00b_od4_ok_s1 <|
  m7bbsl_00b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
