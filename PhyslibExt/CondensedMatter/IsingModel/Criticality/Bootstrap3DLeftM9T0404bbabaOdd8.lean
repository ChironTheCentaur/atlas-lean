/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404bbabaCore

/-!
# Mixed Odd Chunk 8 for `[0.516875,0.517]x[1.39,1.390125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t04_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_04bbaba_od8_0 :
    m9t04_04bbaba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_1 :
    m9t04_04bbaba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_2 :
    m9t04_04bbaba_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_3 :
    m9t04_04bbaba_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_4 :
    m9t04_04bbaba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_5 :
    m9t04_04bbaba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_6 :
    m9t04_04bbaba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_7 :
    m9t04_04bbaba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_8 :
    m9t04_04bbaba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_9 :
    m9t04_04bbaba_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_10 :
    m9t04_04bbaba_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_11 :
    m9t04_04bbaba_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_12 :
    m9t04_04bbaba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_13 :
    m9t04_04bbaba_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_14 :
    m9t04_04bbaba_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_15 :
    m9t04_04bbaba_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_16 :
    m9t04_04bbaba_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_17 :
    m9t04_04bbaba_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_18 :
    m9t04_04bbaba_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_19 :
    m9t04_04bbaba_odBoxOk 8
      ⟨647, 648, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_20 :
    m9t04_04bbaba_odBoxOk 8
      ⟨1296, 1297, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_21 :
    m9t04_04bbaba_odBoxOk 8
      ⟨1297, 1298, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_22 :
    m9t04_04bbaba_odBoxOk 8
      ⟨1298, 1299, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_23 :
    m9t04_04bbaba_odBoxOk 8
      ⟨1299, 1300, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_24 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2600, 2601, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_25 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2601, 2602, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_26 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2602, 2603, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_27 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2603, 2604, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_28 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2604, 2605, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_29 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2605, 2607, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_30 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2607, 2609, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_31 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2609, 2611, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_32 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2611, 2615, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_33 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2615, 2619, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_34 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2619, 2623, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_35 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2623, 2627, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_36 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2627, 2635, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_37 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2635, 2643, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_38 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2643, 2651, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_39 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2651, 2659, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_40 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2659, 2667, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_41 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2667, 2675, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_42 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2675, 2691, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_43 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2691, 2707, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_44 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2707, 2723, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_45 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2723, 2739, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_46 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2739, 2755, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_47 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2755, 2771, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_48 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2771, 2787, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_49 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2787, 2803, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_50 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2803, 2819, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_51 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2819, 2835, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_52 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2835, 2851, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_53 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2851, 2867, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_54 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2867, 2883, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_55 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2883, 2915, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_56 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2915, 2947, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_57 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2947, 2979, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_58 :
    m9t04_04bbaba_odBoxOk 8
      ⟨2979, 3011, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_59 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3011, 3043, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_60 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3043, 3075, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_61 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3075, 3107, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_62 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3107, 3139, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_63 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3139, 3171, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_64 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3171, 3203, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_65 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3203, 3235, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_66 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3235, 3267, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_67 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3267, 3299, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_68 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3299, 3331, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_69 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3331, 3363, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_70 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3363, 3395, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_71 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3395, 3427, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_72 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3427, 3459, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_73 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3459, 3491, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_74 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3491, 3523, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_75 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3523, 3555, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_76 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3555, 3619, 256, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_77 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3619, 3683, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_78 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3683, 3747, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_79 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3747, 3811, 256, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_80 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3811, 3875, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_81 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3875, 3939, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_82 :
    m9t04_04bbaba_odBoxOk 8
      ⟨3939, 4003, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_83 :
    m9t04_04bbaba_odBoxOk 8
      ⟨4003, 4067, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_84 :
    m9t04_04bbaba_odBoxOk 8
      ⟨4067, 4131, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_85 :
    m9t04_04bbaba_odBoxOk 8
      ⟨4131, 4195, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_86 :
    m9t04_04bbaba_odBoxOk 8
      ⟨4195, 4259, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_87 :
    m9t04_04bbaba_odBoxOk 8
      ⟨4259, 4323, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_88 :
    m9t04_04bbaba_odBoxOk 8
      ⟨4323, 4387, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_89 :
    m9t04_04bbaba_odBoxOk 8
      ⟨4387, 4515, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_90 :
    m9t04_04bbaba_odBoxOk 8
      ⟨4515, 4643, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_91 :
    m9t04_04bbaba_odBoxOk 8
      ⟨4643, 4771, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_92 :
    m9t04_04bbaba_odBoxOk 8
      ⟨4771, 4899, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_93 :
    m9t04_04bbaba_odBoxOk 8
      ⟨4899, 5027, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_94 :
    m9t04_04bbaba_odBoxOk 8
      ⟨5027, 5155, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_95 :
    m9t04_04bbaba_odBoxOk 8
      ⟨5155, 5283, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_96 :
    m9t04_04bbaba_odBoxOk 8
      ⟨5283, 5411, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_97 :
    m9t04_04bbaba_odBoxOk 8
      ⟨5411, 5539, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_98 :
    m9t04_04bbaba_odBoxOk 8
      ⟨5539, 5667, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_99 :
    m9t04_04bbaba_odBoxOk 8
      ⟨5667, 5795, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_100 :
    m9t04_04bbaba_odBoxOk 8
      ⟨5795, 5923, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_101 :
    m9t04_04bbaba_odBoxOk 8
      ⟨5923, 6051, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_102 :
    m9t04_04bbaba_odBoxOk 8
      ⟨6051, 6307, 256, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_103 :
    m9t04_04bbaba_odBoxOk 8
      ⟨6307, 6563, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_104 :
    m9t04_04bbaba_odBoxOk 8
      ⟨6563, 6819, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_105 :
    m9t04_04bbaba_odBoxOk 8
      ⟨6819, 7075, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_106 :
    m9t04_04bbaba_odBoxOk 8
      ⟨7075, 7331, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_107 :
    m9t04_04bbaba_odBoxOk 8
      ⟨7331, 7587, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_108 :
    m9t04_04bbaba_odBoxOk 8
      ⟨7587, 7843, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_109 :
    m9t04_04bbaba_odBoxOk 8
      ⟨7843, 8099, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_110 :
    m9t04_04bbaba_odBoxOk 8
      ⟨8099, 8355, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_111 :
    m9t04_04bbaba_odBoxOk 8
      ⟨8355, 8611, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_112 :
    m9t04_04bbaba_odBoxOk 8
      ⟨8611, 8867, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_113 :
    m9t04_04bbaba_odBoxOk 8
      ⟨8867, 9123, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_114 :
    m9t04_04bbaba_odBoxOk 8
      ⟨9123, 9379, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_115 :
    m9t04_04bbaba_odBoxOk 8
      ⟨9379, 9635, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_116 :
    m9t04_04bbaba_odBoxOk 8
      ⟨9635, 9891, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_117 :
    m9t04_04bbaba_odBoxOk 8
      ⟨9891, 10403, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_118 :
    m9t04_04bbaba_odBoxOk 8
      ⟨10403, 10915, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_119 :
    m9t04_04bbaba_odBoxOk 8
      ⟨10915, 11427, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_120 :
    m9t04_04bbaba_odBoxOk 8
      ⟨22854, 23715, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_121 :
    m9t04_04bbaba_odBoxOk 8
      ⟨23715, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 8
      48 1
      3043 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 8
      48 1
      9 1 (m9t04_04bbaba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_59 <|
  hr
private theorem m9t04_04bbaba_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 8
      48 1
      11427 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 8
      48 1
      3043 256 (m9t04_04bbaba_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_119 <|
  hr
private theorem m9t04_04bbaba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 8
      48 1
      11427 256 m9t04_04bbaba_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od8_121 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t04_04bbaba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 8
      48 1
      9 1 m9t04_04bbaba_od8_boxes = true :=
  m9t04_04bbaba_od8_ok_s0 <|
  m9t04_04bbaba_od8_ok_s1 <|
  m9t04_04bbaba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
