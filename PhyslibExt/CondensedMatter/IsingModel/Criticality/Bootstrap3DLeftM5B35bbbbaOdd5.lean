/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaCore

/-!
# Mixed Odd Chunk 5 for `[0.511625,0.512]x[1.32875,1.329375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m5b_35bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_35bbbba_od5_0 :
    m5b_35bbbba_odBoxOk 5
      ⟨48, 49, 8, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_1 :
    m5b_35bbbba_odBoxOk 5
      ⟨98, 99, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_2 :
    m5b_35bbbba_odBoxOk 5
      ⟨99, 100, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_3 :
    m5b_35bbbba_odBoxOk 5
      ⟨100, 101, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_4 :
    m5b_35bbbba_odBoxOk 5
      ⟨101, 102, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_5 :
    m5b_35bbbba_odBoxOk 5
      ⟨102, 103, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_6 :
    m5b_35bbbba_odBoxOk 5
      ⟨103, 104, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_7 :
    m5b_35bbbba_odBoxOk 5
      ⟨208, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_8 :
    m5b_35bbbba_odBoxOk 5
      ⟨209, 210, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_9 :
    m5b_35bbbba_odBoxOk 5
      ⟨210, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_10 :
    m5b_35bbbba_odBoxOk 5
      ⟨211, 212, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_11 :
    m5b_35bbbba_odBoxOk 5
      ⟨212, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_12 :
    m5b_35bbbba_odBoxOk 5
      ⟨213, 214, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_13 :
    m5b_35bbbba_odBoxOk 5
      ⟨214, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_14 :
    m5b_35bbbba_odBoxOk 5
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_15 :
    m5b_35bbbba_odBoxOk 5
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_16 :
    m5b_35bbbba_odBoxOk 5
      ⟨217, 218, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_17 :
    m5b_35bbbba_odBoxOk 5
      ⟨218, 219, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_18 :
    m5b_35bbbba_odBoxOk 5
      ⟨219, 220, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_19 :
    m5b_35bbbba_odBoxOk 5
      ⟨220, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_20 :
    m5b_35bbbba_odBoxOk 5
      ⟨221, 222, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_21 :
    m5b_35bbbba_odBoxOk 5
      ⟨222, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_22 :
    m5b_35bbbba_odBoxOk 5
      ⟨223, 224, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_23 :
    m5b_35bbbba_odBoxOk 5
      ⟨448, 449, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_24 :
    m5b_35bbbba_odBoxOk 5
      ⟨449, 450, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_25 :
    m5b_35bbbba_odBoxOk 5
      ⟨450, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_26 :
    m5b_35bbbba_odBoxOk 5
      ⟨451, 452, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_27 :
    m5b_35bbbba_odBoxOk 5
      ⟨452, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_28 :
    m5b_35bbbba_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_29 :
    m5b_35bbbba_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_30 :
    m5b_35bbbba_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_31 :
    m5b_35bbbba_odBoxOk 5
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_32 :
    m5b_35bbbba_odBoxOk 5
      ⟨457, 458, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_33 :
    m5b_35bbbba_odBoxOk 5
      ⟨458, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_34 :
    m5b_35bbbba_odBoxOk 5
      ⟨459, 460, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_35 :
    m5b_35bbbba_odBoxOk 5
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_36 :
    m5b_35bbbba_odBoxOk 5
      ⟨461, 462, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_37 :
    m5b_35bbbba_odBoxOk 5
      ⟨231, 232, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_38 :
    m5b_35bbbba_odBoxOk 5
      ⟨232, 233, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_39 :
    m5b_35bbbba_odBoxOk 5
      ⟨233, 234, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_40 :
    m5b_35bbbba_odBoxOk 5
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_41 :
    m5b_35bbbba_odBoxOk 5
      ⟨235, 236, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_42 :
    m5b_35bbbba_odBoxOk 5
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_43 :
    m5b_35bbbba_odBoxOk 5
      ⟨237, 238, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_44 :
    m5b_35bbbba_odBoxOk 5
      ⟨238, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_45 :
    m5b_35bbbba_odBoxOk 5
      ⟨239, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_46 :
    m5b_35bbbba_odBoxOk 5
      ⟨241, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_47 :
    m5b_35bbbba_odBoxOk 5
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_48 :
    m5b_35bbbba_odBoxOk 5
      ⟨245, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_49 :
    m5b_35bbbba_odBoxOk 5
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_50 :
    m5b_35bbbba_odBoxOk 5
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_51 :
    m5b_35bbbba_odBoxOk 5
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_52 :
    m5b_35bbbba_odBoxOk 5
      ⟨253, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_53 :
    m5b_35bbbba_odBoxOk 5
      ⟨255, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_54 :
    m5b_35bbbba_odBoxOk 5
      ⟨257, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_55 :
    m5b_35bbbba_odBoxOk 5
      ⟨261, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_56 :
    m5b_35bbbba_odBoxOk 5
      ⟨265, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_57 :
    m5b_35bbbba_odBoxOk 5
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_58 :
    m5b_35bbbba_odBoxOk 5
      ⟨273, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_59 :
    m5b_35bbbba_odBoxOk 5
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_60 :
    m5b_35bbbba_odBoxOk 5
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_61 :
    m5b_35bbbba_odBoxOk 5
      ⟨285, 289, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_62 :
    m5b_35bbbba_odBoxOk 5
      ⟨289, 293, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_63 :
    m5b_35bbbba_odBoxOk 5
      ⟨293, 301, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_64 :
    m5b_35bbbba_odBoxOk 5
      ⟨301, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_65 :
    m5b_35bbbba_odBoxOk 5
      ⟨309, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_66 :
    m5b_35bbbba_odBoxOk 5
      ⟨317, 325, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_67 :
    m5b_35bbbba_odBoxOk 5
      ⟨325, 333, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_68 :
    m5b_35bbbba_odBoxOk 5
      ⟨333, 341, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_69 :
    m5b_35bbbba_odBoxOk 5
      ⟨341, 349, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_70 :
    m5b_35bbbba_odBoxOk 5
      ⟨349, 357, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_71 :
    m5b_35bbbba_odBoxOk 5
      ⟨357, 365, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_72 :
    m5b_35bbbba_odBoxOk 5
      ⟨365, 373, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_73 :
    m5b_35bbbba_odBoxOk 5
      ⟨373, 381, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_74 :
    m5b_35bbbba_odBoxOk 5
      ⟨381, 397, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_75 :
    m5b_35bbbba_odBoxOk 5
      ⟨397, 413, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_76 :
    m5b_35bbbba_odBoxOk 5
      ⟨413, 429, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_77 :
    m5b_35bbbba_odBoxOk 5
      ⟨429, 445, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_78 :
    m5b_35bbbba_odBoxOk 5
      ⟨445, 461, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_79 :
    m5b_35bbbba_odBoxOk 5
      ⟨461, 477, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_80 :
    m5b_35bbbba_odBoxOk 5
      ⟨477, 493, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_81 :
    m5b_35bbbba_odBoxOk 5
      ⟨493, 509, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_82 :
    m5b_35bbbba_odBoxOk 5
      ⟨509, 525, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_83 :
    m5b_35bbbba_odBoxOk 5
      ⟨525, 541, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_84 :
    m5b_35bbbba_odBoxOk 5
      ⟨541, 557, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_85 :
    m5b_35bbbba_odBoxOk 5
      ⟨557, 589, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_86 :
    m5b_35bbbba_odBoxOk 5
      ⟨589, 621, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_87 :
    m5b_35bbbba_odBoxOk 5
      ⟨621, 653, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_88 :
    m5b_35bbbba_odBoxOk 5
      ⟨653, 685, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_89 :
    m5b_35bbbba_odBoxOk 5
      ⟨685, 717, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_90 :
    m5b_35bbbba_odBoxOk 5
      ⟨717, 749, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_91 :
    m5b_35bbbba_odBoxOk 5
      ⟨749, 781, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_92 :
    m5b_35bbbba_odBoxOk 5
      ⟨781, 813, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_93 :
    m5b_35bbbba_odBoxOk 5
      ⟨813, 845, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_94 :
    m5b_35bbbba_odBoxOk 5
      ⟨845, 877, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_95 :
    m5b_35bbbba_odBoxOk 5
      ⟨877, 909, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_96 :
    m5b_35bbbba_odBoxOk 5
      ⟨909, 973, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_97 :
    m5b_35bbbba_odBoxOk 5
      ⟨973, 1037, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_98 :
    m5b_35bbbba_odBoxOk 5
      ⟨1037, 1101, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_99 :
    m5b_35bbbba_odBoxOk 5
      ⟨1101, 1165, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_100 :
    m5b_35bbbba_odBoxOk 5
      ⟨1165, 1229, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_101 :
    m5b_35bbbba_odBoxOk 5
      ⟨1229, 1293, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_102 :
    m5b_35bbbba_odBoxOk 5
      ⟨1293, 1357, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_103 :
    m5b_35bbbba_odBoxOk 5
      ⟨1357, 1421, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_104 :
    m5b_35bbbba_odBoxOk 5
      ⟨2842, 2957, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_105 :
    m5b_35bbbba_odBoxOk 5
      ⟨2957, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 5
      48 1
      281 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 5
      48 1
      6 1 (m5b_35bbbba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_59 <|
  hr
private theorem m5b_35bbbba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 5
      48 1
      281 32 m5b_35bbbba_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od5_105 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_35bbbba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 5
      48 1
      6 1 m5b_35bbbba_od5_boxes = true :=
  m5b_35bbbba_od5_ok_s0 <|
  m5b_35bbbba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
