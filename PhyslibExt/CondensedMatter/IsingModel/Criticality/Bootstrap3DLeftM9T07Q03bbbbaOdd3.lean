/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q03bbbbaCore

/-!
# Mixed Odd Chunk 3 for `[0.516875,0.517]x[1.39825,1.398375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t07q_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_03bbbba_od3_0 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_1 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_2 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_3 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨131, 133, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_4 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨133, 135, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_5 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨135, 137, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_6 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_7 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_8 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_9 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_10 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_11 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_12 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_13 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_14 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_15 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨290, 291, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_16 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_17 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_18 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_19 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_20 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_21 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_22 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_23 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨589, 590, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_24 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_25 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_26 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_27 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_28 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_29 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_30 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_31 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1187, 1188, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_32 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1188, 1189, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_33 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1189, 1190, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_34 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1190, 1191, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_35 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1191, 1192, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_36 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨596, 597, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_37 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨597, 598, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_38 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_39 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_40 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_41 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_42 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨301, 302, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_43 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_44 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_45 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_46 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_47 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_48 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨307, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_49 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_50 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_51 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_52 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_53 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_54 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨319, 321, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_55 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨321, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_56 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨325, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_57 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨329, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_58 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨333, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_59 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨337, 341, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_60 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨341, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_61 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨345, 349, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_62 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨349, 353, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_63 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨353, 357, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_64 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨357, 361, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_65 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨361, 369, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_66 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨369, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_67 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨377, 385, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_68 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨385, 393, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_69 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨393, 401, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_70 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨401, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_71 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨409, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_72 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨417, 425, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_73 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨425, 433, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_74 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨433, 441, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_75 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨441, 449, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_76 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨449, 457, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_77 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨457, 465, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_78 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨465, 473, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_79 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨473, 481, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_80 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨481, 489, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_81 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨489, 497, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_82 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨497, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_83 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨505, 513, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_84 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨513, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_85 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨521, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_86 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨529, 537, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_87 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨537, 545, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_88 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨545, 553, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_89 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨553, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_90 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨561, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_91 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨565, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_92 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨569, 573, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_93 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨573, 577, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_94 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨577, 581, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_95 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨581, 585, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_96 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨585, 589, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_97 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨589, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_98 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨593, 597, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_99 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨597, 601, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_100 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨601, 605, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_101 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨605, 607, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_102 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨607, 609, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_103 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨609, 611, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_104 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨611, 613, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_105 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨613, 615, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_106 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨615, 617, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_107 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨617, 619, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_108 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨619, 621, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_109 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨621, 623, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_110 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨623, 625, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_111 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨625, 627, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_112 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨627, 629, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_113 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨629, 631, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_114 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨631, 633, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_115 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨633, 635, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_116 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨635, 637, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_117 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨637, 639, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_118 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨639, 641, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_119 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨641, 643, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_120 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨643, 645, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_121 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨645, 649, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_122 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨649, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_123 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨653, 657, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_124 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨657, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_125 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨661, 665, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_126 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨665, 669, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_127 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨669, 673, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_128 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨673, 677, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_129 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨677, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_130 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨681, 689, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_131 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨689, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_132 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨697, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_133 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨705, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_134 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨713, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_135 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨721, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_136 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨729, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_137 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨737, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_138 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨745, 753, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_139 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨753, 761, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_140 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨761, 777, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_141 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨777, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_142 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨793, 809, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_143 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨809, 825, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_144 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨825, 841, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_145 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨841, 857, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_146 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨857, 873, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_147 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨873, 889, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_148 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨889, 905, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_149 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨905, 921, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_150 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨921, 937, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_151 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨937, 953, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_152 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨953, 985, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_153 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨985, 1017, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_154 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1017, 1049, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_155 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1049, 1081, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_156 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1081, 1113, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_157 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1113, 1145, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_158 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1145, 1177, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_159 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1177, 1209, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_160 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1209, 1241, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_161 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1241, 1273, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_162 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1273, 1305, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_163 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1305, 1337, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_164 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1337, 1369, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_165 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1369, 1433, 64, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_166 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1433, 1497, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_167 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1497, 1561, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_168 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1561, 1625, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_169 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1625, 1689, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_170 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1689, 1753, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_171 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1753, 1817, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_172 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1817, 1881, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_173 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1881, 1945, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_174 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨1945, 2009, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_175 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨2009, 2073, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_176 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨2073, 2137, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_177 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨2137, 2201, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_178 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨2201, 2265, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_179 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨2265, 2329, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_180 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨2329, 2457, 64, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_181 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨2457, 2585, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_182 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨2585, 2713, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_183 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨2713, 2841, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_184 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨5682, 5913, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_185 :
    m9t07q_03bbbba_odBoxOk 3
      ⟨5913, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 3
      48 1
      341 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 3
      48 1
      4 1 (m9t07q_03bbbba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_59 <|
  hr
private theorem m9t07q_03bbbba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 3
      48 1
      643 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 3
      48 1
      341 64 (m9t07q_03bbbba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_119 <|
  hr
private theorem m9t07q_03bbbba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 3
      48 1
      2329 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 3
      48 1
      643 64 (m9t07q_03bbbba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_179 <|
  hr
private theorem m9t07q_03bbbba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 3
      48 1
      2329 64 m9t07q_03bbbba_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od3_185 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07q_03bbbba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 3
      48 1
      4 1 m9t07q_03bbbba_od3_boxes = true :=
  m9t07q_03bbbba_od3_ok_s0 <|
  m9t07q_03bbbba_od3_ok_s1 <|
  m9t07q_03bbbba_od3_ok_s2 <|
  m9t07q_03bbbba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
