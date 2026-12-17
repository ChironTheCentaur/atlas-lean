/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A10aCore

/-!
# Mixed Even Chunk 2 for `[0.5105,0.512]x[1.16,1.165]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m5a_10a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_10a_ev4_0 :
    m5a_10a_evBoxOk 4 ⟨320, 321, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_1 :
    m5a_10a_evBoxOk 4 ⟨321, 323, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_2 :
    m5a_10a_evBoxOk 4 ⟨323, 325, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_3 :
    m5a_10a_evBoxOk 4 ⟨325, 327, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_4 :
    m5a_10a_evBoxOk 4 ⟨327, 329, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_5 :
    m5a_10a_evBoxOk 4 ⟨329, 331, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_6 :
    m5a_10a_evBoxOk 4 ⟨331, 333, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_7 :
    m5a_10a_evBoxOk 4 ⟨333, 335, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_8 :
    m5a_10a_evBoxOk 4 ⟨335, 337, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_9 :
    m5a_10a_evBoxOk 4 ⟨337, 339, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_10 :
    m5a_10a_evBoxOk 4 ⟨339, 341, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_11 :
    m5a_10a_evBoxOk 4 ⟨341, 343, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_12 :
    m5a_10a_evBoxOk 4 ⟨343, 345, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_13 :
    m5a_10a_evBoxOk 4 ⟨345, 347, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_14 :
    m5a_10a_evBoxOk 4 ⟨347, 349, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_15 :
    m5a_10a_evBoxOk 4 ⟨349, 351, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_16 :
    m5a_10a_evBoxOk 4 ⟨351, 353, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_17 :
    m5a_10a_evBoxOk 4 ⟨353, 355, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_18 :
    m5a_10a_evBoxOk 4 ⟨355, 357, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_19 :
    m5a_10a_evBoxOk 4 ⟨357, 359, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_20 :
    m5a_10a_evBoxOk 4 ⟨359, 361, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_21 :
    m5a_10a_evBoxOk 4 ⟨361, 363, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_22 :
    m5a_10a_evBoxOk 4 ⟨363, 365, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_23 :
    m5a_10a_evBoxOk 4 ⟨365, 367, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_24 :
    m5a_10a_evBoxOk 4 ⟨367, 369, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_25 :
    m5a_10a_evBoxOk 4 ⟨369, 371, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_26 :
    m5a_10a_evBoxOk 4 ⟨371, 373, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_27 :
    m5a_10a_evBoxOk 4 ⟨373, 375, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_28 :
    m5a_10a_evBoxOk 4 ⟨375, 377, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_29 :
    m5a_10a_evBoxOk 4 ⟨377, 379, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_30 :
    m5a_10a_evBoxOk 4 ⟨379, 381, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_31 :
    m5a_10a_evBoxOk 4 ⟨381, 383, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_32 :
    m5a_10a_evBoxOk 4 ⟨383, 385, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_33 :
    m5a_10a_evBoxOk 4 ⟨385, 387, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_34 :
    m5a_10a_evBoxOk 4 ⟨387, 389, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_35 :
    m5a_10a_evBoxOk 4 ⟨389, 391, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_36 :
    m5a_10a_evBoxOk 4 ⟨391, 393, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_37 :
    m5a_10a_evBoxOk 4 ⟨393, 395, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_38 :
    m5a_10a_evBoxOk 4 ⟨395, 397, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_39 :
    m5a_10a_evBoxOk 4 ⟨397, 399, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_40 :
    m5a_10a_evBoxOk 4 ⟨399, 401, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_41 :
    m5a_10a_evBoxOk 4 ⟨401, 405, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_42 :
    m5a_10a_evBoxOk 4 ⟨405, 409, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_43 :
    m5a_10a_evBoxOk 4 ⟨409, 413, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_44 :
    m5a_10a_evBoxOk 4 ⟨413, 417, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_45 :
    m5a_10a_evBoxOk 4 ⟨417, 421, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_46 :
    m5a_10a_evBoxOk 4 ⟨421, 425, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_47 :
    m5a_10a_evBoxOk 4 ⟨425, 429, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_48 :
    m5a_10a_evBoxOk 4 ⟨429, 433, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_49 :
    m5a_10a_evBoxOk 4 ⟨433, 437, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_50 :
    m5a_10a_evBoxOk 4 ⟨437, 441, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_51 :
    m5a_10a_evBoxOk 4 ⟨441, 445, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_52 :
    m5a_10a_evBoxOk 4 ⟨445, 449, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_53 :
    m5a_10a_evBoxOk 4 ⟨449, 453, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_54 :
    m5a_10a_evBoxOk 4 ⟨453, 457, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_55 :
    m5a_10a_evBoxOk 4 ⟨457, 461, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_56 :
    m5a_10a_evBoxOk 4 ⟨461, 465, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_57 :
    m5a_10a_evBoxOk 4 ⟨465, 469, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_58 :
    m5a_10a_evBoxOk 4 ⟨469, 473, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_59 :
    m5a_10a_evBoxOk 4 ⟨473, 477, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_60 :
    m5a_10a_evBoxOk 4 ⟨477, 481, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_61 :
    m5a_10a_evBoxOk 4 ⟨481, 485, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_62 :
    m5a_10a_evBoxOk 4 ⟨485, 489, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_63 :
    m5a_10a_evBoxOk 4 ⟨489, 493, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_64 :
    m5a_10a_evBoxOk 4 ⟨493, 497, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_65 :
    m5a_10a_evBoxOk 4 ⟨497, 501, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_66 :
    m5a_10a_evBoxOk 4 ⟨501, 505, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_67 :
    m5a_10a_evBoxOk 4 ⟨505, 509, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_68 :
    m5a_10a_evBoxOk 4 ⟨509, 513, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_69 :
    m5a_10a_evBoxOk 4 ⟨513, 517, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_70 :
    m5a_10a_evBoxOk 4 ⟨517, 521, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_71 :
    m5a_10a_evBoxOk 4 ⟨521, 525, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_72 :
    m5a_10a_evBoxOk 4 ⟨525, 533, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_73 :
    m5a_10a_evBoxOk 4 ⟨533, 541, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_74 :
    m5a_10a_evBoxOk 4 ⟨541, 549, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_75 :
    m5a_10a_evBoxOk 4 ⟨549, 557, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_76 :
    m5a_10a_evBoxOk 4 ⟨557, 565, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_77 :
    m5a_10a_evBoxOk 4 ⟨565, 573, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_78 :
    m5a_10a_evBoxOk 4 ⟨573, 581, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_79 :
    m5a_10a_evBoxOk 4 ⟨581, 589, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_80 :
    m5a_10a_evBoxOk 4 ⟨589, 597, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_81 :
    m5a_10a_evBoxOk 4 ⟨597, 605, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_82 :
    m5a_10a_evBoxOk 4 ⟨605, 613, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_83 :
    m5a_10a_evBoxOk 4 ⟨613, 621, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_84 :
    m5a_10a_evBoxOk 4 ⟨621, 629, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_85 :
    m5a_10a_evBoxOk 4 ⟨629, 637, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_86 :
    m5a_10a_evBoxOk 4 ⟨637, 653, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_87 :
    m5a_10a_evBoxOk 4 ⟨653, 669, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_88 :
    m5a_10a_evBoxOk 4 ⟨669, 685, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_89 :
    m5a_10a_evBoxOk 4 ⟨685, 701, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_90 :
    m5a_10a_evBoxOk 4 ⟨701, 717, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_91 :
    m5a_10a_evBoxOk 4 ⟨717, 733, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_92 :
    m5a_10a_evBoxOk 4 ⟨733, 749, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_93 :
    m5a_10a_evBoxOk 4 ⟨749, 765, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_94 :
    m5a_10a_evBoxOk 4 ⟨765, 781, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_95 :
    m5a_10a_evBoxOk 4 ⟨781, 797, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_96 :
    m5a_10a_evBoxOk 4 ⟨797, 813, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_97 :
    m5a_10a_evBoxOk 4 ⟨813, 829, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_98 :
    m5a_10a_evBoxOk 4 ⟨829, 845, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_99 :
    m5a_10a_evBoxOk 4 ⟨845, 861, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_100 :
    m5a_10a_evBoxOk 4 ⟨861, 893, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_101 :
    m5a_10a_evBoxOk 4 ⟨893, 925, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_102 :
    m5a_10a_evBoxOk 4 ⟨925, 957, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_103 :
    m5a_10a_evBoxOk 4 ⟨957, 989, 64, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_104 :
    m5a_10a_evBoxOk 4 ⟨989, 1021, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_105 :
    m5a_10a_evBoxOk 4 ⟨1021, 1053, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_106 :
    m5a_10a_evBoxOk 4 ⟨1053, 1085, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_107 :
    m5a_10a_evBoxOk 4 ⟨1085, 1117, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_108 :
    m5a_10a_evBoxOk 4 ⟨1117, 1149, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_109 :
    m5a_10a_evBoxOk 4 ⟨1149, 1181, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_110 :
    m5a_10a_evBoxOk 4 ⟨1181, 1213, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_111 :
    m5a_10a_evBoxOk 4 ⟨1213, 1245, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_112 :
    m5a_10a_evBoxOk 4 ⟨1245, 1277, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_113 :
    m5a_10a_evBoxOk 4 ⟨1277, 1309, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_114 :
    m5a_10a_evBoxOk 4 ⟨1309, 1341, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_115 :
    m5a_10a_evBoxOk 4 ⟨1341, 1405, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_116 :
    m5a_10a_evBoxOk 4 ⟨1405, 1469, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_117 :
    m5a_10a_evBoxOk 4 ⟨1469, 1533, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_118 :
    m5a_10a_evBoxOk 4 ⟨1533, 1597, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_119 :
    m5a_10a_evBoxOk 4 ⟨1597, 1661, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_120 :
    m5a_10a_evBoxOk 4 ⟨1661, 1725, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_121 :
    m5a_10a_evBoxOk 4 ⟨1725, 1789, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_122 :
    m5a_10a_evBoxOk 4 ⟨1789, 1853, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_123 :
    m5a_10a_evBoxOk 4 ⟨1853, 1917, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_124 :
    m5a_10a_evBoxOk 4 ⟨1917, 1981, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_125 :
    m5a_10a_evBoxOk 4 ⟨1981, 2045, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_126 :
    m5a_10a_evBoxOk 4 ⟨2045, 2109, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_127 :
    m5a_10a_evBoxOk 4 ⟨2109, 2173, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_128 :
    m5a_10a_evBoxOk 4 ⟨2173, 2237, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_129 :
    m5a_10a_evBoxOk 4 ⟨2237, 2301, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_130 :
    m5a_10a_evBoxOk 4 ⟨2301, 2365, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_131 :
    m5a_10a_evBoxOk 4 ⟨2365, 2493, 64, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_132 :
    m5a_10a_evBoxOk 4 ⟨2493, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_10a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_10a_m11 m5a_10a_m12 m5a_10a_m22
      m5a_10a_m11Col m5a_10a_m12Col m5a_10a_m22Col
      m5a_10a_hsI m5a_10a_hσI m5a_10a_heI
      4 40 1
      477 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_10a_m11 m5a_10a_m12 m5a_10a_m22
      m5a_10a_m11Col m5a_10a_m12Col m5a_10a_m22Col
      m5a_10a_hsI m5a_10a_hσI m5a_10a_heI
      4 40 1
      5 1 (m5a_10a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_59 <|
  hr
private theorem m5a_10a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_10a_m11 m5a_10a_m12 m5a_10a_m22
      m5a_10a_m11Col m5a_10a_m12Col m5a_10a_m22Col
      m5a_10a_hsI m5a_10a_hσI m5a_10a_heI
      4 40 1
      1661 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_10a_m11 m5a_10a_m12 m5a_10a_m22
      m5a_10a_m11Col m5a_10a_m12Col m5a_10a_m22Col
      m5a_10a_hsI m5a_10a_hσI m5a_10a_heI
      4 40 1
      477 64 (m5a_10a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_119 <|
  hr
private theorem m5a_10a_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_10a_m11 m5a_10a_m12 m5a_10a_m22
      m5a_10a_m11Col m5a_10a_m12Col m5a_10a_m22Col
      m5a_10a_hsI m5a_10a_hσI m5a_10a_heI
      4 40 1
      1661 64 m5a_10a_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_10a_ev4_132 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5a_10a_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_10a_m11 m5a_10a_m12 m5a_10a_m22
      m5a_10a_m11Col m5a_10a_m12Col m5a_10a_m22Col
      m5a_10a_hsI m5a_10a_hσI m5a_10a_heI
      4 40 1
      5 1 m5a_10a_ev4_boxes = true :=
  m5a_10a_ev4_ok_s0 <|
  m5a_10a_ev4_ok_s1 <|
  m5a_10a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
