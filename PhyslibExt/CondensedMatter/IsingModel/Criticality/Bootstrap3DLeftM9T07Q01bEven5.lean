/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q01bCore

/-!
# Mixed Even Chunk 5 for `[0.5155,0.516]x[1.398,1.3985]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `m9t07q_01b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_01b_ev10_0 :
    m9t07q_01b_evBoxOk 10 ⟨704, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_1 :
    m9t07q_01b_evBoxOk 10 ⟨705, 706, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_2 :
    m9t07q_01b_evBoxOk 10 ⟨706, 707, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_3 :
    m9t07q_01b_evBoxOk 10 ⟨707, 708, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_4 :
    m9t07q_01b_evBoxOk 10 ⟨708, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_5 :
    m9t07q_01b_evBoxOk 10 ⟨709, 710, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_6 :
    m9t07q_01b_evBoxOk 10 ⟨355, 356, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_7 :
    m9t07q_01b_evBoxOk 10 ⟨356, 357, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_8 :
    m9t07q_01b_evBoxOk 10 ⟨357, 358, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_9 :
    m9t07q_01b_evBoxOk 10 ⟨358, 359, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_10 :
    m9t07q_01b_evBoxOk 10 ⟨359, 360, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_11 :
    m9t07q_01b_evBoxOk 10 ⟨360, 361, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_12 :
    m9t07q_01b_evBoxOk 10 ⟨361, 362, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_13 :
    m9t07q_01b_evBoxOk 10 ⟨362, 363, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_14 :
    m9t07q_01b_evBoxOk 10 ⟨363, 364, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_15 :
    m9t07q_01b_evBoxOk 10 ⟨364, 365, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_16 :
    m9t07q_01b_evBoxOk 10 ⟨365, 366, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_17 :
    m9t07q_01b_evBoxOk 10 ⟨183, 184, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_18 :
    m9t07q_01b_evBoxOk 10 ⟨184, 185, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_19 :
    m9t07q_01b_evBoxOk 10 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_20 :
    m9t07q_01b_evBoxOk 10 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_21 :
    m9t07q_01b_evBoxOk 10 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_22 :
    m9t07q_01b_evBoxOk 10 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_23 :
    m9t07q_01b_evBoxOk 10 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_24 :
    m9t07q_01b_evBoxOk 10 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_25 :
    m9t07q_01b_evBoxOk 10 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_26 :
    m9t07q_01b_evBoxOk 10 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_27 :
    m9t07q_01b_evBoxOk 10 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_28 :
    m9t07q_01b_evBoxOk 10 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_29 :
    m9t07q_01b_evBoxOk 10 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_30 :
    m9t07q_01b_evBoxOk 10 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_31 :
    m9t07q_01b_evBoxOk 10 ⟨197, 198, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_32 :
    m9t07q_01b_evBoxOk 10 ⟨198, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_33 :
    m9t07q_01b_evBoxOk 10 ⟨199, 200, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_34 :
    m9t07q_01b_evBoxOk 10 ⟨200, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_35 :
    m9t07q_01b_evBoxOk 10 ⟨201, 202, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_36 :
    m9t07q_01b_evBoxOk 10 ⟨202, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_37 :
    m9t07q_01b_evBoxOk 10 ⟨203, 204, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_38 :
    m9t07q_01b_evBoxOk 10 ⟨204, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_39 :
    m9t07q_01b_evBoxOk 10 ⟨205, 206, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_40 :
    m9t07q_01b_evBoxOk 10 ⟨206, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_41 :
    m9t07q_01b_evBoxOk 10 ⟨207, 208, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_42 :
    m9t07q_01b_evBoxOk 10 ⟨208, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_43 :
    m9t07q_01b_evBoxOk 10 ⟨209, 210, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_44 :
    m9t07q_01b_evBoxOk 10 ⟨210, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_45 :
    m9t07q_01b_evBoxOk 10 ⟨211, 212, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_46 :
    m9t07q_01b_evBoxOk 10 ⟨212, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_47 :
    m9t07q_01b_evBoxOk 10 ⟨213, 214, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_48 :
    m9t07q_01b_evBoxOk 10 ⟨214, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_49 :
    m9t07q_01b_evBoxOk 10 ⟨215, 217, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_50 :
    m9t07q_01b_evBoxOk 10 ⟨217, 219, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_51 :
    m9t07q_01b_evBoxOk 10 ⟨219, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_52 :
    m9t07q_01b_evBoxOk 10 ⟨221, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_53 :
    m9t07q_01b_evBoxOk 10 ⟨223, 225, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_54 :
    m9t07q_01b_evBoxOk 10 ⟨225, 227, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_55 :
    m9t07q_01b_evBoxOk 10 ⟨227, 229, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_56 :
    m9t07q_01b_evBoxOk 10 ⟨229, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_57 :
    m9t07q_01b_evBoxOk 10 ⟨231, 233, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_58 :
    m9t07q_01b_evBoxOk 10 ⟨233, 235, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_59 :
    m9t07q_01b_evBoxOk 10 ⟨235, 237, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_60 :
    m9t07q_01b_evBoxOk 10 ⟨237, 239, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_61 :
    m9t07q_01b_evBoxOk 10 ⟨239, 241, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_62 :
    m9t07q_01b_evBoxOk 10 ⟨241, 243, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_63 :
    m9t07q_01b_evBoxOk 10 ⟨243, 245, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_64 :
    m9t07q_01b_evBoxOk 10 ⟨245, 247, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_65 :
    m9t07q_01b_evBoxOk 10 ⟨247, 249, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_66 :
    m9t07q_01b_evBoxOk 10 ⟨249, 251, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_67 :
    m9t07q_01b_evBoxOk 10 ⟨251, 253, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_68 :
    m9t07q_01b_evBoxOk 10 ⟨253, 255, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_69 :
    m9t07q_01b_evBoxOk 10 ⟨255, 257, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_70 :
    m9t07q_01b_evBoxOk 10 ⟨257, 259, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_71 :
    m9t07q_01b_evBoxOk 10 ⟨259, 261, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_72 :
    m9t07q_01b_evBoxOk 10 ⟨261, 263, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_73 :
    m9t07q_01b_evBoxOk 10 ⟨263, 267, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_74 :
    m9t07q_01b_evBoxOk 10 ⟨267, 271, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_75 :
    m9t07q_01b_evBoxOk 10 ⟨271, 275, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_76 :
    m9t07q_01b_evBoxOk 10 ⟨275, 279, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_77 :
    m9t07q_01b_evBoxOk 10 ⟨279, 283, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_78 :
    m9t07q_01b_evBoxOk 10 ⟨283, 287, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_79 :
    m9t07q_01b_evBoxOk 10 ⟨287, 291, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_80 :
    m9t07q_01b_evBoxOk 10 ⟨291, 295, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_81 :
    m9t07q_01b_evBoxOk 10 ⟨295, 299, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_82 :
    m9t07q_01b_evBoxOk 10 ⟨299, 303, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_83 :
    m9t07q_01b_evBoxOk 10 ⟨303, 307, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_84 :
    m9t07q_01b_evBoxOk 10 ⟨307, 311, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_85 :
    m9t07q_01b_evBoxOk 10 ⟨311, 315, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_86 :
    m9t07q_01b_evBoxOk 10 ⟨315, 319, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_87 :
    m9t07q_01b_evBoxOk 10 ⟨319, 323, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_88 :
    m9t07q_01b_evBoxOk 10 ⟨323, 327, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_89 :
    m9t07q_01b_evBoxOk 10 ⟨327, 331, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_90 :
    m9t07q_01b_evBoxOk 10 ⟨331, 339, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_91 :
    m9t07q_01b_evBoxOk 10 ⟨339, 347, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_92 :
    m9t07q_01b_evBoxOk 10 ⟨347, 355, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_93 :
    m9t07q_01b_evBoxOk 10 ⟨355, 363, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_94 :
    m9t07q_01b_evBoxOk 10 ⟨363, 371, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_95 :
    m9t07q_01b_evBoxOk 10 ⟨371, 379, 16, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_96 :
    m9t07q_01b_evBoxOk 10 ⟨379, 387, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_97 :
    m9t07q_01b_evBoxOk 10 ⟨387, 395, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_98 :
    m9t07q_01b_evBoxOk 10 ⟨395, 403, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_99 :
    m9t07q_01b_evBoxOk 10 ⟨403, 411, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_100 :
    m9t07q_01b_evBoxOk 10 ⟨411, 419, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_101 :
    m9t07q_01b_evBoxOk 10 ⟨419, 427, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_102 :
    m9t07q_01b_evBoxOk 10 ⟨427, 435, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_103 :
    m9t07q_01b_evBoxOk 10 ⟨435, 443, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_104 :
    m9t07q_01b_evBoxOk 10 ⟨443, 459, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_105 :
    m9t07q_01b_evBoxOk 10 ⟨459, 475, 16, 10, 5, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_106 :
    m9t07q_01b_evBoxOk 10 ⟨475, 491, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_107 :
    m9t07q_01b_evBoxOk 10 ⟨491, 507, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_108 :
    m9t07q_01b_evBoxOk 10 ⟨507, 523, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_109 :
    m9t07q_01b_evBoxOk 10 ⟨523, 539, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_110 :
    m9t07q_01b_evBoxOk 10 ⟨539, 555, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_111 :
    m9t07q_01b_evBoxOk 10 ⟨555, 571, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_112 :
    m9t07q_01b_evBoxOk 10 ⟨571, 587, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_113 :
    m9t07q_01b_evBoxOk 10 ⟨587, 603, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_114 :
    m9t07q_01b_evBoxOk 10 ⟨603, 619, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_115 :
    m9t07q_01b_evBoxOk 10 ⟨619, 635, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_116 :
    m9t07q_01b_evBoxOk 10 ⟨635, 651, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_117 :
    m9t07q_01b_evBoxOk 10 ⟨651, 667, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_118 :
    m9t07q_01b_evBoxOk 10 ⟨667, 683, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_119 :
    m9t07q_01b_evBoxOk 10 ⟨683, 699, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_120 :
    m9t07q_01b_evBoxOk 10 ⟨699, 715, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_121 :
    m9t07q_01b_evBoxOk 10 ⟨715, 747, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_122 :
    m9t07q_01b_evBoxOk 10 ⟨747, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01b_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01b_m11 m9t07q_01b_m12 m9t07q_01b_m22
      m9t07q_01b_m11Col m9t07q_01b_m12Col m9t07q_01b_m22Col
      m9t07q_01b_hsI m9t07q_01b_hσI m9t07q_01b_heI
      10 48 1
      237 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01b_m11 m9t07q_01b_m12 m9t07q_01b_m22
      m9t07q_01b_m11Col m9t07q_01b_m12Col m9t07q_01b_m22Col
      m9t07q_01b_hsI m9t07q_01b_hσI m9t07q_01b_heI
      10 48 1
      11 1 (m9t07q_01b_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_59 <|
  hr
private theorem m9t07q_01b_ev10_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01b_m11 m9t07q_01b_m12 m9t07q_01b_m22
      m9t07q_01b_m11Col m9t07q_01b_m12Col m9t07q_01b_m22Col
      m9t07q_01b_hsI m9t07q_01b_hσI m9t07q_01b_heI
      10 48 1
      699 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01b_m11 m9t07q_01b_m12 m9t07q_01b_m22
      m9t07q_01b_m11Col m9t07q_01b_m12Col m9t07q_01b_m22Col
      m9t07q_01b_hsI m9t07q_01b_hσI m9t07q_01b_heI
      10 48 1
      237 16 (m9t07q_01b_ev10_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_119 <|
  hr
private theorem m9t07q_01b_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01b_m11 m9t07q_01b_m12 m9t07q_01b_m22
      m9t07q_01b_m11Col m9t07q_01b_m12Col m9t07q_01b_m22Col
      m9t07q_01b_hsI m9t07q_01b_hσI m9t07q_01b_heI
      10 48 1
      699 16 m9t07q_01b_ev10_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01b_ev10_122 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t07q_01b_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01b_m11 m9t07q_01b_m12 m9t07q_01b_m22
      m9t07q_01b_m11Col m9t07q_01b_m12Col m9t07q_01b_m22Col
      m9t07q_01b_hsI m9t07q_01b_hσI m9t07q_01b_heI
      10 48 1
      11 1 m9t07q_01b_ev10_boxes = true :=
  m9t07q_01b_ev10_ok_s0 <|
  m9t07q_01b_ev10_ok_s1 <|
  m9t07q_01b_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
