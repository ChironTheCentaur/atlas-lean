/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A4R00Core

/-!
# Mixed Odd Chunk 5 for `[0.5165,0.517]x[1.36625,1.367813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9a4r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9a4r_00_od5_0 :
    m9a4r_00_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_1 :
    m9a4r_00_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_2 :
    m9a4r_00_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_3 :
    m9a4r_00_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_4 :
    m9a4r_00_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_5 :
    m9a4r_00_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_6 :
    m9a4r_00_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_7 :
    m9a4r_00_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_8 :
    m9a4r_00_odBoxOk 5
      ⟨203, 204, 32, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_9 :
    m9a4r_00_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_10 :
    m9a4r_00_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_11 :
    m9a4r_00_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_12 :
    m9a4r_00_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_13 :
    m9a4r_00_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_14 :
    m9a4r_00_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_15 :
    m9a4r_00_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_16 :
    m9a4r_00_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_17 :
    m9a4r_00_odBoxOk 5
      ⟨416, 417, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_18 :
    m9a4r_00_odBoxOk 5
      ⟨417, 418, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_19 :
    m9a4r_00_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_20 :
    m9a4r_00_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_21 :
    m9a4r_00_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_22 :
    m9a4r_00_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_23 :
    m9a4r_00_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_24 :
    m9a4r_00_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_25 :
    m9a4r_00_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_26 :
    m9a4r_00_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_27 :
    m9a4r_00_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_28 :
    m9a4r_00_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_29 :
    m9a4r_00_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_30 :
    m9a4r_00_odBoxOk 5
      ⟨429, 431, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_31 :
    m9a4r_00_odBoxOk 5
      ⟨431, 433, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_32 :
    m9a4r_00_odBoxOk 5
      ⟨433, 435, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_33 :
    m9a4r_00_odBoxOk 5
      ⟨435, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_34 :
    m9a4r_00_odBoxOk 5
      ⟨437, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_35 :
    m9a4r_00_odBoxOk 5
      ⟨439, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_36 :
    m9a4r_00_odBoxOk 5
      ⟨441, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_37 :
    m9a4r_00_odBoxOk 5
      ⟨443, 445, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_38 :
    m9a4r_00_odBoxOk 5
      ⟨445, 447, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_39 :
    m9a4r_00_odBoxOk 5
      ⟨447, 449, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_40 :
    m9a4r_00_odBoxOk 5
      ⟨449, 451, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_41 :
    m9a4r_00_odBoxOk 5
      ⟨451, 453, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_42 :
    m9a4r_00_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_43 :
    m9a4r_00_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_44 :
    m9a4r_00_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_45 :
    m9a4r_00_odBoxOk 5
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_46 :
    m9a4r_00_odBoxOk 5
      ⟨457, 458, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_47 :
    m9a4r_00_odBoxOk 5
      ⟨458, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_48 :
    m9a4r_00_odBoxOk 5
      ⟨459, 460, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_49 :
    m9a4r_00_odBoxOk 5
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_50 :
    m9a4r_00_odBoxOk 5
      ⟨461, 462, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_51 :
    m9a4r_00_odBoxOk 5
      ⟨462, 463, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_52 :
    m9a4r_00_odBoxOk 5
      ⟨463, 464, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_53 :
    m9a4r_00_odBoxOk 5
      ⟨464, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_54 :
    m9a4r_00_odBoxOk 5
      ⟨465, 466, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_55 :
    m9a4r_00_odBoxOk 5
      ⟨466, 467, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_56 :
    m9a4r_00_odBoxOk 5
      ⟨467, 468, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_57 :
    m9a4r_00_odBoxOk 5
      ⟨468, 469, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_58 :
    m9a4r_00_odBoxOk 5
      ⟨469, 470, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_59 :
    m9a4r_00_odBoxOk 5
      ⟨470, 471, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_60 :
    m9a4r_00_odBoxOk 5
      ⟨471, 472, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_61 :
    m9a4r_00_odBoxOk 5
      ⟨472, 473, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_62 :
    m9a4r_00_odBoxOk 5
      ⟨473, 474, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_63 :
    m9a4r_00_odBoxOk 5
      ⟨474, 475, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_64 :
    m9a4r_00_odBoxOk 5
      ⟨475, 477, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_65 :
    m9a4r_00_odBoxOk 5
      ⟨477, 479, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_66 :
    m9a4r_00_odBoxOk 5
      ⟨479, 481, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_67 :
    m9a4r_00_odBoxOk 5
      ⟨481, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_68 :
    m9a4r_00_odBoxOk 5
      ⟨483, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_69 :
    m9a4r_00_odBoxOk 5
      ⟨485, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_70 :
    m9a4r_00_odBoxOk 5
      ⟨487, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_71 :
    m9a4r_00_odBoxOk 5
      ⟨489, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_72 :
    m9a4r_00_odBoxOk 5
      ⟨491, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_73 :
    m9a4r_00_odBoxOk 5
      ⟨493, 495, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_74 :
    m9a4r_00_odBoxOk 5
      ⟨495, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_75 :
    m9a4r_00_odBoxOk 5
      ⟨497, 499, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_76 :
    m9a4r_00_odBoxOk 5
      ⟨499, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_77 :
    m9a4r_00_odBoxOk 5
      ⟨501, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_78 :
    m9a4r_00_odBoxOk 5
      ⟨505, 509, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_79 :
    m9a4r_00_odBoxOk 5
      ⟨509, 513, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_80 :
    m9a4r_00_odBoxOk 5
      ⟨513, 517, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_81 :
    m9a4r_00_odBoxOk 5
      ⟨517, 521, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_82 :
    m9a4r_00_odBoxOk 5
      ⟨521, 525, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_83 :
    m9a4r_00_odBoxOk 5
      ⟨525, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_84 :
    m9a4r_00_odBoxOk 5
      ⟨529, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_85 :
    m9a4r_00_odBoxOk 5
      ⟨533, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_86 :
    m9a4r_00_odBoxOk 5
      ⟨537, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_87 :
    m9a4r_00_odBoxOk 5
      ⟨541, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_88 :
    m9a4r_00_odBoxOk 5
      ⟨545, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_89 :
    m9a4r_00_odBoxOk 5
      ⟨549, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_90 :
    m9a4r_00_odBoxOk 5
      ⟨553, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_91 :
    m9a4r_00_odBoxOk 5
      ⟨557, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_92 :
    m9a4r_00_odBoxOk 5
      ⟨565, 573, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_93 :
    m9a4r_00_odBoxOk 5
      ⟨573, 581, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_94 :
    m9a4r_00_odBoxOk 5
      ⟨581, 589, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_95 :
    m9a4r_00_odBoxOk 5
      ⟨589, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_96 :
    m9a4r_00_odBoxOk 5
      ⟨597, 605, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_97 :
    m9a4r_00_odBoxOk 5
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_98 :
    m9a4r_00_odBoxOk 5
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_99 :
    m9a4r_00_odBoxOk 5
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_100 :
    m9a4r_00_odBoxOk 5
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_101 :
    m9a4r_00_odBoxOk 5
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_102 :
    m9a4r_00_odBoxOk 5
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_103 :
    m9a4r_00_odBoxOk 5
      ⟨653, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_104 :
    m9a4r_00_odBoxOk 5
      ⟨661, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_105 :
    m9a4r_00_odBoxOk 5
      ⟨669, 677, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_106 :
    m9a4r_00_odBoxOk 5
      ⟨677, 685, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_107 :
    m9a4r_00_odBoxOk 5
      ⟨685, 693, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_108 :
    m9a4r_00_odBoxOk 5
      ⟨693, 701, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_109 :
    m9a4r_00_odBoxOk 5
      ⟨701, 717, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_110 :
    m9a4r_00_odBoxOk 5
      ⟨717, 733, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_111 :
    m9a4r_00_odBoxOk 5
      ⟨733, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_112 :
    m9a4r_00_odBoxOk 5
      ⟨749, 765, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_113 :
    m9a4r_00_odBoxOk 5
      ⟨765, 781, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_114 :
    m9a4r_00_odBoxOk 5
      ⟨781, 797, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_115 :
    m9a4r_00_odBoxOk 5
      ⟨797, 813, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_116 :
    m9a4r_00_odBoxOk 5
      ⟨813, 829, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_117 :
    m9a4r_00_odBoxOk 5
      ⟨829, 845, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_118 :
    m9a4r_00_odBoxOk 5
      ⟨845, 861, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_119 :
    m9a4r_00_odBoxOk 5
      ⟨861, 877, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_120 :
    m9a4r_00_odBoxOk 5
      ⟨877, 893, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_121 :
    m9a4r_00_odBoxOk 5
      ⟨893, 909, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_122 :
    m9a4r_00_odBoxOk 5
      ⟨909, 925, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_123 :
    m9a4r_00_odBoxOk 5
      ⟨925, 957, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_124 :
    m9a4r_00_odBoxOk 5
      ⟨957, 989, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_125 :
    m9a4r_00_odBoxOk 5
      ⟨989, 1021, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_126 :
    m9a4r_00_odBoxOk 5
      ⟨1021, 1053, 64, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_127 :
    m9a4r_00_odBoxOk 5
      ⟨1053, 1085, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_128 :
    m9a4r_00_odBoxOk 5
      ⟨1085, 1117, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_129 :
    m9a4r_00_odBoxOk 5
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_130 :
    m9a4r_00_odBoxOk 5
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_131 :
    m9a4r_00_odBoxOk 5
      ⟨1181, 1213, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_132 :
    m9a4r_00_odBoxOk 5
      ⟨1213, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_133 :
    m9a4r_00_odBoxOk 5
      ⟨1245, 1309, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_134 :
    m9a4r_00_odBoxOk 5
      ⟨1309, 1373, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_135 :
    m9a4r_00_odBoxOk 5
      ⟨1373, 1437, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_136 :
    m9a4r_00_odBoxOk 5
      ⟨1437, 1501, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_137 :
    m9a4r_00_odBoxOk 5
      ⟨1501, 1565, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_138 :
    m9a4r_00_odBoxOk 5
      ⟨1565, 1629, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_139 :
    m9a4r_00_odBoxOk 5
      ⟨1629, 1693, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_140 :
    m9a4r_00_odBoxOk 5
      ⟨1693, 1757, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_141 :
    m9a4r_00_odBoxOk 5
      ⟨1757, 1821, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_142 :
    m9a4r_00_odBoxOk 5
      ⟨1821, 1949, 64, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_143 :
    m9a4r_00_odBoxOk 5
      ⟨1949, 2077, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_144 :
    m9a4r_00_odBoxOk 5
      ⟨2077, 2205, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_145 :
    m9a4r_00_odBoxOk 5
      ⟨2205, 2333, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_146 :
    m9a4r_00_odBoxOk 5
      ⟨2333, 2461, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_147 :
    m9a4r_00_odBoxOk 5
      ⟨2461, 2589, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_148 :
    m9a4r_00_odBoxOk 5
      ⟨2589, 2717, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_149 :
    m9a4r_00_odBoxOk 5
      ⟨2717, 2845, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_150 :
    m9a4r_00_odBoxOk 5
      ⟨2845, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 5
      48 1
      471 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 5
      48 1
      6 1 (m9a4r_00_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_59 <|
  hr
private theorem m9a4r_00_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 5
      48 1
      877 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 5
      48 1
      471 64 (m9a4r_00_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_119 <|
  hr
private theorem m9a4r_00_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 5
      48 1
      877 64 m9a4r_00_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od5_150 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9a4r_00_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 5
      48 1
      6 1 m9a4r_00_od5_boxes = true :=
  m9a4r_00_od5_ok_s0 <|
  m9a4r_00_od5_ok_s1 <|
  m9a4r_00_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
