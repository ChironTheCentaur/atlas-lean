/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbabaCore

/-!
# Mixed Odd Chunk 5 for `[0.515,0.51525]x[1.359375,1.36]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m8b_15bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_15bbaba_od5_0 :
    m8b_15bbaba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_1 :
    m8b_15bbaba_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_2 :
    m8b_15bbaba_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_3 :
    m8b_15bbaba_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_4 :
    m8b_15bbaba_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_5 :
    m8b_15bbaba_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_6 :
    m8b_15bbaba_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_7 :
    m8b_15bbaba_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_8 :
    m8b_15bbaba_odBoxOk 5
      ⟨202, 203, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_9 :
    m8b_15bbaba_odBoxOk 5
      ⟨203, 204, 32, 42, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_10 :
    m8b_15bbaba_odBoxOk 5
      ⟨408, 409, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_11 :
    m8b_15bbaba_odBoxOk 5
      ⟨409, 410, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_12 :
    m8b_15bbaba_odBoxOk 5
      ⟨410, 411, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_13 :
    m8b_15bbaba_odBoxOk 5
      ⟨411, 412, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_14 :
    m8b_15bbaba_odBoxOk 5
      ⟨412, 413, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_15 :
    m8b_15bbaba_odBoxOk 5
      ⟨413, 414, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_16 :
    m8b_15bbaba_odBoxOk 5
      ⟨414, 415, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_17 :
    m8b_15bbaba_odBoxOk 5
      ⟨415, 417, 64, 42, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_18 :
    m8b_15bbaba_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_19 :
    m8b_15bbaba_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_20 :
    m8b_15bbaba_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_21 :
    m8b_15bbaba_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_22 :
    m8b_15bbaba_odBoxOk 5
      ⟨421, 423, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_23 :
    m8b_15bbaba_odBoxOk 5
      ⟨423, 425, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_24 :
    m8b_15bbaba_odBoxOk 5
      ⟨425, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_25 :
    m8b_15bbaba_odBoxOk 5
      ⟨427, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_26 :
    m8b_15bbaba_odBoxOk 5
      ⟨429, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_27 :
    m8b_15bbaba_odBoxOk 5
      ⟨431, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_28 :
    m8b_15bbaba_odBoxOk 5
      ⟨433, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_29 :
    m8b_15bbaba_odBoxOk 5
      ⟨435, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_30 :
    m8b_15bbaba_odBoxOk 5
      ⟨437, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_31 :
    m8b_15bbaba_odBoxOk 5
      ⟨439, 441, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_32 :
    m8b_15bbaba_odBoxOk 5
      ⟨441, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_33 :
    m8b_15bbaba_odBoxOk 5
      ⟨443, 445, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_34 :
    m8b_15bbaba_odBoxOk 5
      ⟨445, 447, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_35 :
    m8b_15bbaba_odBoxOk 5
      ⟨447, 449, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_36 :
    m8b_15bbaba_odBoxOk 5
      ⟨449, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_37 :
    m8b_15bbaba_odBoxOk 5
      ⟨451, 453, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_38 :
    m8b_15bbaba_odBoxOk 5
      ⟨453, 455, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_39 :
    m8b_15bbaba_odBoxOk 5
      ⟨455, 457, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_40 :
    m8b_15bbaba_odBoxOk 5
      ⟨457, 459, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_41 :
    m8b_15bbaba_odBoxOk 5
      ⟨459, 461, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_42 :
    m8b_15bbaba_odBoxOk 5
      ⟨461, 463, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_43 :
    m8b_15bbaba_odBoxOk 5
      ⟨463, 465, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_44 :
    m8b_15bbaba_odBoxOk 5
      ⟨465, 467, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_45 :
    m8b_15bbaba_odBoxOk 5
      ⟨467, 469, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_46 :
    m8b_15bbaba_odBoxOk 5
      ⟨469, 471, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_47 :
    m8b_15bbaba_odBoxOk 5
      ⟨471, 473, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_48 :
    m8b_15bbaba_odBoxOk 5
      ⟨473, 475, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_49 :
    m8b_15bbaba_odBoxOk 5
      ⟨475, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_50 :
    m8b_15bbaba_odBoxOk 5
      ⟨477, 479, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_51 :
    m8b_15bbaba_odBoxOk 5
      ⟨479, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_52 :
    m8b_15bbaba_odBoxOk 5
      ⟨481, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_53 :
    m8b_15bbaba_odBoxOk 5
      ⟨483, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_54 :
    m8b_15bbaba_odBoxOk 5
      ⟨485, 487, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_55 :
    m8b_15bbaba_odBoxOk 5
      ⟨487, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_56 :
    m8b_15bbaba_odBoxOk 5
      ⟨489, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_57 :
    m8b_15bbaba_odBoxOk 5
      ⟨493, 497, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_58 :
    m8b_15bbaba_odBoxOk 5
      ⟨497, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_59 :
    m8b_15bbaba_odBoxOk 5
      ⟨501, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_60 :
    m8b_15bbaba_odBoxOk 5
      ⟨505, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_61 :
    m8b_15bbaba_odBoxOk 5
      ⟨509, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_62 :
    m8b_15bbaba_odBoxOk 5
      ⟨513, 517, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_63 :
    m8b_15bbaba_odBoxOk 5
      ⟨517, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_64 :
    m8b_15bbaba_odBoxOk 5
      ⟨521, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_65 :
    m8b_15bbaba_odBoxOk 5
      ⟨525, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_66 :
    m8b_15bbaba_odBoxOk 5
      ⟨529, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_67 :
    m8b_15bbaba_odBoxOk 5
      ⟨533, 541, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_68 :
    m8b_15bbaba_odBoxOk 5
      ⟨541, 549, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_69 :
    m8b_15bbaba_odBoxOk 5
      ⟨549, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_70 :
    m8b_15bbaba_odBoxOk 5
      ⟨557, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_71 :
    m8b_15bbaba_odBoxOk 5
      ⟨565, 573, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_72 :
    m8b_15bbaba_odBoxOk 5
      ⟨573, 581, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_73 :
    m8b_15bbaba_odBoxOk 5
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_74 :
    m8b_15bbaba_odBoxOk 5
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_75 :
    m8b_15bbaba_odBoxOk 5
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_76 :
    m8b_15bbaba_odBoxOk 5
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_77 :
    m8b_15bbaba_odBoxOk 5
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_78 :
    m8b_15bbaba_odBoxOk 5
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_79 :
    m8b_15bbaba_odBoxOk 5
      ⟨629, 637, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_80 :
    m8b_15bbaba_odBoxOk 5
      ⟨637, 645, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_81 :
    m8b_15bbaba_odBoxOk 5
      ⟨645, 653, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_82 :
    m8b_15bbaba_odBoxOk 5
      ⟨653, 669, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_83 :
    m8b_15bbaba_odBoxOk 5
      ⟨669, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_84 :
    m8b_15bbaba_odBoxOk 5
      ⟨685, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_85 :
    m8b_15bbaba_odBoxOk 5
      ⟨701, 717, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_86 :
    m8b_15bbaba_odBoxOk 5
      ⟨717, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_87 :
    m8b_15bbaba_odBoxOk 5
      ⟨733, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_88 :
    m8b_15bbaba_odBoxOk 5
      ⟨749, 765, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_89 :
    m8b_15bbaba_odBoxOk 5
      ⟨765, 781, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_90 :
    m8b_15bbaba_odBoxOk 5
      ⟨781, 797, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_91 :
    m8b_15bbaba_odBoxOk 5
      ⟨797, 813, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_92 :
    m8b_15bbaba_odBoxOk 5
      ⟨813, 829, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_93 :
    m8b_15bbaba_odBoxOk 5
      ⟨829, 845, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_94 :
    m8b_15bbaba_odBoxOk 5
      ⟨845, 861, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_95 :
    m8b_15bbaba_odBoxOk 5
      ⟨861, 877, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_96 :
    m8b_15bbaba_odBoxOk 5
      ⟨877, 893, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_97 :
    m8b_15bbaba_odBoxOk 5
      ⟨893, 909, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_98 :
    m8b_15bbaba_odBoxOk 5
      ⟨909, 925, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_99 :
    m8b_15bbaba_odBoxOk 5
      ⟨925, 957, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_100 :
    m8b_15bbaba_odBoxOk 5
      ⟨957, 989, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_101 :
    m8b_15bbaba_odBoxOk 5
      ⟨989, 1021, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_102 :
    m8b_15bbaba_odBoxOk 5
      ⟨1021, 1053, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_103 :
    m8b_15bbaba_odBoxOk 5
      ⟨1053, 1085, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_104 :
    m8b_15bbaba_odBoxOk 5
      ⟨1085, 1117, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_105 :
    m8b_15bbaba_odBoxOk 5
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_106 :
    m8b_15bbaba_odBoxOk 5
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_107 :
    m8b_15bbaba_odBoxOk 5
      ⟨1181, 1213, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_108 :
    m8b_15bbaba_odBoxOk 5
      ⟨1213, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_109 :
    m8b_15bbaba_odBoxOk 5
      ⟨1245, 1277, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_110 :
    m8b_15bbaba_odBoxOk 5
      ⟨1277, 1341, 64, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_111 :
    m8b_15bbaba_odBoxOk 5
      ⟨1341, 1405, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_112 :
    m8b_15bbaba_odBoxOk 5
      ⟨1405, 1469, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_113 :
    m8b_15bbaba_odBoxOk 5
      ⟨1469, 1533, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_114 :
    m8b_15bbaba_odBoxOk 5
      ⟨1533, 1597, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_115 :
    m8b_15bbaba_odBoxOk 5
      ⟨1597, 1661, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_116 :
    m8b_15bbaba_odBoxOk 5
      ⟨1661, 1725, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_117 :
    m8b_15bbaba_odBoxOk 5
      ⟨1725, 1789, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_118 :
    m8b_15bbaba_odBoxOk 5
      ⟨1789, 1853, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_119 :
    m8b_15bbaba_odBoxOk 5
      ⟨1853, 1917, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_120 :
    m8b_15bbaba_odBoxOk 5
      ⟨1917, 1981, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_121 :
    m8b_15bbaba_odBoxOk 5
      ⟨1981, 2109, 64, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_122 :
    m8b_15bbaba_odBoxOk 5
      ⟨2109, 2237, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_123 :
    m8b_15bbaba_odBoxOk 5
      ⟨2237, 2365, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_124 :
    m8b_15bbaba_odBoxOk 5
      ⟨2365, 2493, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_125 :
    m8b_15bbaba_odBoxOk 5
      ⟨2493, 2621, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_126 :
    m8b_15bbaba_odBoxOk 5
      ⟨2621, 2749, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_127 :
    m8b_15bbaba_odBoxOk 5
      ⟨2749, 2877, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_128 :
    m8b_15bbaba_odBoxOk 5
      ⟨2877, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 5
      48 1
      505 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 5
      48 1
      6 1 (m8b_15bbaba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_59 <|
  hr
private theorem m8b_15bbaba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 5
      48 1
      1917 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 5
      48 1
      505 64 (m8b_15bbaba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_119 <|
  hr
private theorem m8b_15bbaba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 5
      48 1
      1917 64 m8b_15bbaba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od5_128 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_15bbaba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 5
      48 1
      6 1 m8b_15bbaba_od5_boxes = true :=
  m8b_15bbaba_od5_ok_s0 <|
  m8b_15bbaba_od5_ok_s1 <|
  m8b_15bbaba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
