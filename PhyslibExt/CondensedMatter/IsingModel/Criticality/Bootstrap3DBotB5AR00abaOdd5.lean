/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00abaCore

/-!
# Mixed Odd Chunk 5 for `[0.51805,0.5184]x[1.375,1.375354]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b5ar_00aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_00aba_od5_0 :
    b5ar_00aba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_1 :
    b5ar_00aba_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_2 :
    b5ar_00aba_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_3 :
    b5ar_00aba_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_4 :
    b5ar_00aba_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_5 :
    b5ar_00aba_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_6 :
    b5ar_00aba_odBoxOk 5
      ⟨400, 401, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_7 :
    b5ar_00aba_odBoxOk 5
      ⟨401, 402, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_8 :
    b5ar_00aba_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_9 :
    b5ar_00aba_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_10 :
    b5ar_00aba_odBoxOk 5
      ⟨404, 405, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_11 :
    b5ar_00aba_odBoxOk 5
      ⟨405, 406, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_12 :
    b5ar_00aba_odBoxOk 5
      ⟨812, 813, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_13 :
    b5ar_00aba_odBoxOk 5
      ⟨813, 814, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_14 :
    b5ar_00aba_odBoxOk 5
      ⟨814, 815, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_15 :
    b5ar_00aba_odBoxOk 5
      ⟨815, 816, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_16 :
    b5ar_00aba_odBoxOk 5
      ⟨408, 409, 64, 42, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_17 :
    b5ar_00aba_odBoxOk 5
      ⟨409, 410, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_18 :
    b5ar_00aba_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_19 :
    b5ar_00aba_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_20 :
    b5ar_00aba_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_21 :
    b5ar_00aba_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_22 :
    b5ar_00aba_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_23 :
    b5ar_00aba_odBoxOk 5
      ⟨415, 416, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_24 :
    b5ar_00aba_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_25 :
    b5ar_00aba_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_26 :
    b5ar_00aba_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_27 :
    b5ar_00aba_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_28 :
    b5ar_00aba_odBoxOk 5
      ⟨210, 211, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_29 :
    b5ar_00aba_odBoxOk 5
      ⟨211, 212, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_30 :
    b5ar_00aba_odBoxOk 5
      ⟨212, 213, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_31 :
    b5ar_00aba_odBoxOk 5
      ⟨213, 214, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_32 :
    b5ar_00aba_odBoxOk 5
      ⟨214, 215, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_33 :
    b5ar_00aba_odBoxOk 5
      ⟨215, 216, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_34 :
    b5ar_00aba_odBoxOk 5
      ⟨216, 217, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_35 :
    b5ar_00aba_odBoxOk 5
      ⟨217, 218, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_36 :
    b5ar_00aba_odBoxOk 5
      ⟨218, 219, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_37 :
    b5ar_00aba_odBoxOk 5
      ⟨219, 220, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_38 :
    b5ar_00aba_odBoxOk 5
      ⟨220, 221, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_39 :
    b5ar_00aba_odBoxOk 5
      ⟨221, 222, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_40 :
    b5ar_00aba_odBoxOk 5
      ⟨444, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_41 :
    b5ar_00aba_odBoxOk 5
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_42 :
    b5ar_00aba_odBoxOk 5
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_43 :
    b5ar_00aba_odBoxOk 5
      ⟨447, 448, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_44 :
    b5ar_00aba_odBoxOk 5
      ⟨448, 449, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_45 :
    b5ar_00aba_odBoxOk 5
      ⟨449, 450, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_46 :
    b5ar_00aba_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_47 :
    b5ar_00aba_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_48 :
    b5ar_00aba_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_49 :
    b5ar_00aba_odBoxOk 5
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_50 :
    b5ar_00aba_odBoxOk 5
      ⟨454, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_51 :
    b5ar_00aba_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_52 :
    b5ar_00aba_odBoxOk 5
      ⟨456, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_53 :
    b5ar_00aba_odBoxOk 5
      ⟨457, 458, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_54 :
    b5ar_00aba_odBoxOk 5
      ⟨458, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_55 :
    b5ar_00aba_odBoxOk 5
      ⟨459, 460, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_56 :
    b5ar_00aba_odBoxOk 5
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_57 :
    b5ar_00aba_odBoxOk 5
      ⟨461, 462, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_58 :
    b5ar_00aba_odBoxOk 5
      ⟨231, 232, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_59 :
    b5ar_00aba_odBoxOk 5
      ⟨232, 233, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_60 :
    b5ar_00aba_odBoxOk 5
      ⟨233, 234, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_61 :
    b5ar_00aba_odBoxOk 5
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_62 :
    b5ar_00aba_odBoxOk 5
      ⟨235, 236, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_63 :
    b5ar_00aba_odBoxOk 5
      ⟨236, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_64 :
    b5ar_00aba_odBoxOk 5
      ⟨237, 238, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_65 :
    b5ar_00aba_odBoxOk 5
      ⟨238, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_66 :
    b5ar_00aba_odBoxOk 5
      ⟨239, 241, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_67 :
    b5ar_00aba_odBoxOk 5
      ⟨241, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_68 :
    b5ar_00aba_odBoxOk 5
      ⟨243, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_69 :
    b5ar_00aba_odBoxOk 5
      ⟨245, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_70 :
    b5ar_00aba_odBoxOk 5
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_71 :
    b5ar_00aba_odBoxOk 5
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_72 :
    b5ar_00aba_odBoxOk 5
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_73 :
    b5ar_00aba_odBoxOk 5
      ⟨253, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_74 :
    b5ar_00aba_odBoxOk 5
      ⟨255, 259, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_75 :
    b5ar_00aba_odBoxOk 5
      ⟨259, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_76 :
    b5ar_00aba_odBoxOk 5
      ⟨263, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_77 :
    b5ar_00aba_odBoxOk 5
      ⟨267, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_78 :
    b5ar_00aba_odBoxOk 5
      ⟨271, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_79 :
    b5ar_00aba_odBoxOk 5
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_80 :
    b5ar_00aba_odBoxOk 5
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_81 :
    b5ar_00aba_odBoxOk 5
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_82 :
    b5ar_00aba_odBoxOk 5
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_83 :
    b5ar_00aba_odBoxOk 5
      ⟨291, 295, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_84 :
    b5ar_00aba_odBoxOk 5
      ⟨295, 303, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_85 :
    b5ar_00aba_odBoxOk 5
      ⟨303, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_86 :
    b5ar_00aba_odBoxOk 5
      ⟨311, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_87 :
    b5ar_00aba_odBoxOk 5
      ⟨319, 327, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_88 :
    b5ar_00aba_odBoxOk 5
      ⟨327, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_89 :
    b5ar_00aba_odBoxOk 5
      ⟨335, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_90 :
    b5ar_00aba_odBoxOk 5
      ⟨343, 351, 32, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_91 :
    b5ar_00aba_odBoxOk 5
      ⟨351, 359, 32, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_92 :
    b5ar_00aba_odBoxOk 5
      ⟨359, 367, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_93 :
    b5ar_00aba_odBoxOk 5
      ⟨367, 375, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_94 :
    b5ar_00aba_odBoxOk 5
      ⟨375, 383, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_95 :
    b5ar_00aba_odBoxOk 5
      ⟨383, 391, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_96 :
    b5ar_00aba_odBoxOk 5
      ⟨391, 399, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_97 :
    b5ar_00aba_odBoxOk 5
      ⟨399, 407, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_98 :
    b5ar_00aba_odBoxOk 5
      ⟨407, 415, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_99 :
    b5ar_00aba_odBoxOk 5
      ⟨415, 431, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_100 :
    b5ar_00aba_odBoxOk 5
      ⟨431, 447, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_101 :
    b5ar_00aba_odBoxOk 5
      ⟨447, 463, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_102 :
    b5ar_00aba_odBoxOk 5
      ⟨463, 479, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_103 :
    b5ar_00aba_odBoxOk 5
      ⟨479, 495, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_104 :
    b5ar_00aba_odBoxOk 5
      ⟨495, 511, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_105 :
    b5ar_00aba_odBoxOk 5
      ⟨511, 527, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_106 :
    b5ar_00aba_odBoxOk 5
      ⟨527, 543, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_107 :
    b5ar_00aba_odBoxOk 5
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_108 :
    b5ar_00aba_odBoxOk 5
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_109 :
    b5ar_00aba_odBoxOk 5
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_110 :
    b5ar_00aba_odBoxOk 5
      ⟨591, 623, 32, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_111 :
    b5ar_00aba_odBoxOk 5
      ⟨623, 655, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_112 :
    b5ar_00aba_odBoxOk 5
      ⟨655, 687, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_113 :
    b5ar_00aba_odBoxOk 5
      ⟨687, 719, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_114 :
    b5ar_00aba_odBoxOk 5
      ⟨719, 751, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_115 :
    b5ar_00aba_odBoxOk 5
      ⟨751, 783, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_116 :
    b5ar_00aba_odBoxOk 5
      ⟨783, 815, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_117 :
    b5ar_00aba_odBoxOk 5
      ⟨815, 879, 32, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_118 :
    b5ar_00aba_odBoxOk 5
      ⟨879, 943, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_119 :
    b5ar_00aba_odBoxOk 5
      ⟨943, 1007, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_120 :
    b5ar_00aba_odBoxOk 5
      ⟨1007, 1071, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_121 :
    b5ar_00aba_odBoxOk 5
      ⟨1071, 1135, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_122 :
    b5ar_00aba_odBoxOk 5
      ⟨1135, 1199, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_123 :
    b5ar_00aba_odBoxOk 5
      ⟨1199, 1263, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_124 :
    b5ar_00aba_odBoxOk 5
      ⟨1263, 1391, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_125 :
    b5ar_00aba_odBoxOk 5
      ⟨1391, 1519, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_126 :
    b5ar_00aba_odBoxOk 5
      ⟨1519, 1536, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 5
      48 1
      233 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 5
      48 1
      6 1 (b5ar_00aba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_59 <|
  hr
private theorem b5ar_00aba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 5
      48 1
      1007 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 5
      48 1
      233 32 (b5ar_00aba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_119 <|
  hr
private theorem b5ar_00aba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 5
      48 1
      1007 32 b5ar_00aba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aba_od5_126 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_00aba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 5
      48 1
      6 1 b5ar_00aba_od5_boxes = true :=
  b5ar_00aba_od5_ok_s0 <|
  b5ar_00aba_od5_ok_s1 <|
  b5ar_00aba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
