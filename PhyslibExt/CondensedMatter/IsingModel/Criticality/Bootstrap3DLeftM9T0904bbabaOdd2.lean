/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaCore

/-!
# Mixed Odd Chunk 2 for `[0.516875,0.517]x[1.4,1.400125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9t09_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04bbaba_od2_0 :
    m9t09_04bbaba_odBoxOk 2
      ⟨48, 49, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_1 :
    m9t09_04bbaba_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_2 :
    m9t09_04bbaba_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_3 :
    m9t09_04bbaba_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_4 :
    m9t09_04bbaba_odBoxOk 2
      ⟨52, 53, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_5 :
    m9t09_04bbaba_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_6 :
    m9t09_04bbaba_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_7 :
    m9t09_04bbaba_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_8 :
    m9t09_04bbaba_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_9 :
    m9t09_04bbaba_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_10 :
    m9t09_04bbaba_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_11 :
    m9t09_04bbaba_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_12 :
    m9t09_04bbaba_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_13 :
    m9t09_04bbaba_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_14 :
    m9t09_04bbaba_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_15 :
    m9t09_04bbaba_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_16 :
    m9t09_04bbaba_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_17 :
    m9t09_04bbaba_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_18 :
    m9t09_04bbaba_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_19 :
    m9t09_04bbaba_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_20 :
    m9t09_04bbaba_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_21 :
    m9t09_04bbaba_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_22 :
    m9t09_04bbaba_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_23 :
    m9t09_04bbaba_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_24 :
    m9t09_04bbaba_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_25 :
    m9t09_04bbaba_odBoxOk 2
      ⟨238, 239, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_26 :
    m9t09_04bbaba_odBoxOk 2
      ⟨239, 240, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_27 :
    m9t09_04bbaba_odBoxOk 2
      ⟨240, 241, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_28 :
    m9t09_04bbaba_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_29 :
    m9t09_04bbaba_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_30 :
    m9t09_04bbaba_odBoxOk 2
      ⟨243, 244, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_31 :
    m9t09_04bbaba_odBoxOk 2
      ⟨244, 245, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_32 :
    m9t09_04bbaba_odBoxOk 2
      ⟨490, 491, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_33 :
    m9t09_04bbaba_odBoxOk 2
      ⟨491, 492, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_34 :
    m9t09_04bbaba_odBoxOk 2
      ⟨492, 493, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_35 :
    m9t09_04bbaba_odBoxOk 2
      ⟨493, 494, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_36 :
    m9t09_04bbaba_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_37 :
    m9t09_04bbaba_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_38 :
    m9t09_04bbaba_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_39 :
    m9t09_04bbaba_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_40 :
    m9t09_04bbaba_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_41 :
    m9t09_04bbaba_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_42 :
    m9t09_04bbaba_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_43 :
    m9t09_04bbaba_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_44 :
    m9t09_04bbaba_odBoxOk 2
      ⟨502, 503, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_45 :
    m9t09_04bbaba_odBoxOk 2
      ⟨503, 504, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_46 :
    m9t09_04bbaba_odBoxOk 2
      ⟨504, 505, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_47 :
    m9t09_04bbaba_odBoxOk 2
      ⟨505, 506, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_48 :
    m9t09_04bbaba_odBoxOk 2
      ⟨506, 507, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_49 :
    m9t09_04bbaba_odBoxOk 2
      ⟨507, 508, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_50 :
    m9t09_04bbaba_odBoxOk 2
      ⟨508, 509, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_51 :
    m9t09_04bbaba_odBoxOk 2
      ⟨509, 510, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_52 :
    m9t09_04bbaba_odBoxOk 2
      ⟨510, 511, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_53 :
    m9t09_04bbaba_odBoxOk 2
      ⟨511, 512, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_54 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1024, 1025, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_55 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1025, 1026, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_56 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1026, 1027, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_57 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1027, 1028, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_58 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1028, 1029, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_59 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1029, 1030, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_60 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1030, 1031, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_61 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1031, 1032, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_62 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1032, 1033, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_63 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1033, 1034, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_64 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1034, 1035, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_65 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1035, 1036, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_66 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1036, 1037, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_67 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1037, 1038, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_68 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1038, 1039, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_69 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1039, 1040, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_70 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1040, 1041, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_71 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1041, 1042, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_72 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1042, 1043, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_73 :
    m9t09_04bbaba_odBoxOk 2
      ⟨1043, 1044, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_74 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2088, 2089, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_75 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2089, 2090, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_76 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2090, 2091, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_77 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2091, 2092, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_78 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2092, 2093, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_79 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2093, 2094, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_80 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2094, 2095, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_81 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2095, 2096, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_82 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2096, 2097, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_83 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2097, 2098, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_84 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2098, 2099, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_85 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2099, 2100, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_86 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2100, 2101, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_87 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2101, 2102, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_88 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2102, 2103, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_89 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2103, 2104, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_90 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2104, 2105, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_91 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2105, 2106, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_92 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2106, 2107, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_93 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2107, 2108, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_94 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2108, 2109, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_95 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2109, 2110, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_96 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2110, 2111, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_97 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2111, 2112, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_98 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2112, 2113, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_99 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2113, 2114, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_100 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2114, 2115, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_101 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2115, 2116, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_102 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2116, 2117, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_103 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2117, 2118, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_104 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2118, 2119, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_105 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2119, 2120, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_106 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2120, 2121, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_107 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2121, 2122, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_108 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2122, 2123, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_109 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2123, 2124, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_110 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2124, 2125, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_111 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2125, 2126, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_112 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2126, 2127, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_113 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2127, 2128, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_114 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2128, 2129, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_115 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2129, 2131, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_116 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2131, 2133, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_117 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2133, 2135, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_118 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2135, 2137, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_119 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2137, 2139, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_120 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2139, 2141, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_121 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2141, 2143, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_122 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2143, 2145, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_123 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2145, 2147, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_124 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2147, 2149, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_125 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2149, 2151, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_126 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2151, 2153, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_127 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2153, 2155, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_128 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2155, 2157, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_129 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2157, 2159, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_130 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2159, 2161, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_131 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2161, 2163, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_132 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2163, 2165, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_133 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2165, 2167, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_134 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2167, 2169, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_135 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2169, 2171, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_136 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2171, 2173, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_137 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2173, 2175, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_138 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2175, 2177, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_139 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2177, 2179, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_140 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2179, 2181, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_141 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2181, 2183, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_142 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2183, 2185, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_143 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2185, 2187, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_144 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2187, 2189, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_145 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2189, 2191, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_146 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2191, 2193, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_147 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2193, 2197, 512, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_148 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2197, 2201, 512, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_149 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2201, 2205, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_150 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2205, 2209, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_151 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2209, 2213, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_152 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2213, 2217, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_153 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2217, 2221, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_154 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2221, 2225, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_155 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2225, 2229, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_156 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2229, 2233, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_157 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2233, 2237, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_158 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2237, 2241, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_159 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2241, 2245, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_160 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2245, 2249, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_161 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2249, 2253, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_162 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2253, 2257, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_163 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2257, 2261, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_164 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2261, 2265, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_165 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2265, 2269, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_166 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2269, 2273, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_167 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2273, 2277, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_168 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2277, 2281, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_169 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2281, 2285, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_170 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2285, 2289, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_171 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2289, 2293, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_172 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2293, 2297, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_173 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2297, 2301, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_174 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2301, 2305, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_175 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2305, 2309, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_176 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2309, 2313, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_177 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2313, 2317, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_178 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2317, 2321, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_179 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2321, 2325, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_180 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2325, 2329, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_181 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2329, 2333, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_182 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2333, 2337, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_183 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2337, 2341, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_184 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2341, 2345, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_185 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2345, 2349, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_186 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2349, 2353, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_187 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2353, 2357, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_188 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2357, 2361, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_189 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2361, 2365, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_190 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2365, 2369, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_191 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2369, 2373, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_192 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2373, 2377, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_193 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2377, 2381, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_194 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2381, 2385, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_195 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2385, 2389, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_196 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2389, 2393, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_197 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2393, 2397, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_198 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2397, 2401, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_199 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2401, 2405, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_200 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2405, 2409, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_201 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2409, 2413, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_202 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2413, 2417, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_203 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2417, 2421, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_204 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2421, 2425, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_205 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2425, 2429, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_206 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2429, 2433, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_207 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2433, 2437, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_208 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2437, 2441, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_209 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2441, 2445, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_210 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2445, 2449, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_211 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2449, 2453, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_212 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2453, 2457, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_213 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2457, 2461, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_214 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2461, 2465, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_215 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2465, 2469, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_216 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2469, 2473, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_217 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2473, 2477, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_218 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2477, 2481, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_219 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2481, 2485, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_220 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2485, 2489, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_221 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2489, 2493, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_222 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2493, 2497, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_223 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2497, 2501, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_224 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2501, 2505, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_225 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2505, 2509, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_226 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2509, 2513, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_227 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2513, 2517, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_228 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2517, 2521, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_229 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2521, 2525, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_230 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2525, 2529, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_231 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2529, 2533, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_232 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2533, 2537, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_233 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2537, 2541, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_234 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2541, 2545, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_235 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2545, 2549, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_236 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2549, 2553, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_237 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2553, 2557, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_238 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2557, 2561, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_239 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2561, 2565, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_240 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2565, 2569, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_241 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2569, 2573, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_242 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2573, 2577, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_243 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2577, 2581, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_244 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2581, 2585, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_245 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2585, 2589, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_246 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2589, 2593, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_247 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2593, 2601, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_248 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2601, 2609, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_249 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2609, 2617, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_250 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2617, 2625, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_251 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2625, 2633, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_252 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2633, 2641, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_253 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2641, 2649, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_254 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2649, 2657, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_255 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2657, 2665, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_256 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2665, 2673, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_257 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2673, 2681, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_258 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2681, 2689, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_259 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2689, 2697, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_260 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2697, 2705, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_261 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2705, 2713, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_262 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2713, 2721, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_263 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2721, 2729, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_264 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2729, 2737, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_265 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2737, 2745, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_266 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2745, 2753, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_267 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2753, 2761, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_268 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2761, 2769, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_269 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2769, 2777, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_270 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2777, 2785, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_271 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2785, 2793, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_272 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2793, 2801, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_273 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2801, 2809, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_274 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2809, 2817, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_275 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2817, 2825, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_276 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2825, 2833, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_277 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2833, 2841, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_278 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2841, 2849, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_279 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2849, 2857, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_280 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2857, 2865, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_281 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2865, 2873, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_282 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2873, 2881, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_283 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2881, 2889, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_284 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2889, 2897, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_285 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2897, 2905, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_286 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2905, 2913, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_287 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2913, 2921, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_288 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2921, 2929, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_289 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2929, 2937, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_290 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2937, 2953, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_291 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2953, 2969, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_292 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2969, 2985, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_293 :
    m9t09_04bbaba_odBoxOk 2
      ⟨2985, 3001, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_294 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3001, 3017, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_295 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3017, 3033, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_296 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3033, 3049, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_297 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3049, 3065, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_298 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3065, 3081, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_299 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3081, 3097, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_300 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3097, 3113, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_301 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3113, 3129, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_302 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3129, 3145, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_303 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3145, 3161, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_304 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3161, 3177, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_305 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3177, 3193, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_306 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3193, 3209, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_307 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3209, 3225, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_308 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3225, 3241, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_309 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3241, 3257, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_310 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3257, 3273, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_311 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3273, 3289, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_312 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3289, 3305, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_313 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3305, 3321, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_314 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3321, 3337, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_315 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3337, 3353, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_316 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3353, 3369, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_317 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3369, 3385, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_318 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3385, 3401, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_319 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3401, 3417, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_320 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3417, 3433, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_321 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3433, 3449, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_322 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3449, 3465, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_323 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3465, 3481, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_324 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3481, 3497, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_325 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3497, 3513, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_326 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3513, 3529, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_327 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3529, 3545, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_328 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3545, 3561, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_329 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3561, 3577, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_330 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3577, 3593, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_331 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3593, 3609, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_332 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3609, 3625, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_333 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3625, 3641, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_334 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3641, 3657, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_335 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3657, 3673, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_336 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3673, 3689, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_337 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3689, 3705, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_338 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3705, 3721, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_339 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3721, 3737, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_340 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3737, 3753, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_341 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3753, 3769, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_342 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3769, 3785, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_343 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3785, 3801, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_344 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3801, 3817, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_345 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3817, 3833, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_346 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3833, 3849, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_347 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3849, 3865, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_348 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3865, 3897, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_349 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3897, 3929, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_350 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3929, 3961, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_351 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3961, 3993, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_352 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3993, 4025, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_353 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4025, 4057, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_354 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4057, 4089, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_355 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4089, 4121, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_356 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4121, 4153, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_357 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4153, 4185, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_358 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4185, 4217, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_359 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4217, 4249, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_360 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4249, 4281, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_361 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4281, 4313, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_362 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4313, 4345, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_363 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4345, 4377, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_364 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4377, 4409, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_365 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4409, 4441, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_366 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4441, 4473, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_367 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4473, 4505, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_368 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4505, 4537, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_369 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4537, 4569, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_370 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4569, 4633, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_371 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4633, 4697, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_372 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4697, 4761, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_373 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4761, 4825, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_374 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4825, 4889, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_375 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4889, 4953, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_376 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4953, 5017, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_377 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5017, 5081, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_378 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5081, 5145, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_379 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5145, 5209, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_380 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5209, 5273, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_381 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5273, 5337, 512, 38, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_382 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5337, 5401, 512, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_383 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5401, 5465, 512, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_384 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5465, 5529, 512, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_385 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5529, 5593, 512, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_386 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5593, 5657, 512, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_387 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5657, 5721, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_388 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5721, 5849, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_389 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5849, 5977, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_390 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5977, 6105, 512, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_391 :
    m9t09_04bbaba_odBoxOk 2
      ⟨6105, 6233, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_392 :
    m9t09_04bbaba_odBoxOk 2
      ⟨6233, 6361, 512, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_393 :
    m9t09_04bbaba_odBoxOk 2
      ⟨6361, 6489, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_394 :
    m9t09_04bbaba_odBoxOk 2
      ⟨6489, 6617, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_395 :
    m9t09_04bbaba_odBoxOk 2
      ⟨6617, 6745, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_396 :
    m9t09_04bbaba_odBoxOk 2
      ⟨6745, 6873, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_397 :
    m9t09_04bbaba_odBoxOk 2
      ⟨6873, 7001, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_398 :
    m9t09_04bbaba_odBoxOk 2
      ⟨7001, 7129, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_399 :
    m9t09_04bbaba_odBoxOk 2
      ⟨7129, 7257, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_400 :
    m9t09_04bbaba_odBoxOk 2
      ⟨7257, 7385, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_401 :
    m9t09_04bbaba_odBoxOk 2
      ⟨7385, 7513, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_402 :
    m9t09_04bbaba_odBoxOk 2
      ⟨7513, 7641, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_403 :
    m9t09_04bbaba_odBoxOk 2
      ⟨7641, 7769, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_404 :
    m9t09_04bbaba_odBoxOk 2
      ⟨7769, 8025, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_405 :
    m9t09_04bbaba_odBoxOk 2
      ⟨8025, 8281, 512, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_406 :
    m9t09_04bbaba_odBoxOk 2
      ⟨8281, 8537, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_407 :
    m9t09_04bbaba_odBoxOk 2
      ⟨8537, 8793, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_408 :
    m9t09_04bbaba_odBoxOk 2
      ⟨8793, 9049, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_409 :
    m9t09_04bbaba_odBoxOk 2
      ⟨9049, 9305, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_410 :
    m9t09_04bbaba_odBoxOk 2
      ⟨9305, 9561, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_411 :
    m9t09_04bbaba_odBoxOk 2
      ⟨9561, 9817, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_412 :
    m9t09_04bbaba_odBoxOk 2
      ⟨9817, 10073, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_413 :
    m9t09_04bbaba_odBoxOk 2
      ⟨10073, 10329, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_414 :
    m9t09_04bbaba_odBoxOk 2
      ⟨10329, 10585, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_415 :
    m9t09_04bbaba_odBoxOk 2
      ⟨10585, 10841, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_416 :
    m9t09_04bbaba_odBoxOk 2
      ⟨10841, 11097, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_417 :
    m9t09_04bbaba_odBoxOk 2
      ⟨11097, 11353, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_418 :
    m9t09_04bbaba_odBoxOk 2
      ⟨11353, 11609, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_419 :
    m9t09_04bbaba_odBoxOk 2
      ⟨11609, 12121, 512, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_420 :
    m9t09_04bbaba_odBoxOk 2
      ⟨12121, 12633, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_421 :
    m9t09_04bbaba_odBoxOk 2
      ⟨12633, 13145, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_422 :
    m9t09_04bbaba_odBoxOk 2
      ⟨13145, 13657, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_423 :
    m9t09_04bbaba_odBoxOk 2
      ⟨13657, 14169, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_424 :
    m9t09_04bbaba_odBoxOk 2
      ⟨14169, 14681, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_425 :
    m9t09_04bbaba_odBoxOk 2
      ⟨14681, 15193, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_426 :
    m9t09_04bbaba_odBoxOk 2
      ⟨15193, 15705, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_427 :
    m9t09_04bbaba_odBoxOk 2
      ⟨15705, 16217, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_428 :
    m9t09_04bbaba_odBoxOk 2
      ⟨16217, 16729, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_429 :
    m9t09_04bbaba_odBoxOk 2
      ⟨16729, 17241, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_430 :
    m9t09_04bbaba_odBoxOk 2
      ⟨17241, 17753, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_431 :
    m9t09_04bbaba_odBoxOk 2
      ⟨17753, 18265, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_432 :
    m9t09_04bbaba_odBoxOk 2
      ⟨18265, 18777, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_433 :
    m9t09_04bbaba_odBoxOk 2
      ⟨18777, 19289, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_434 :
    m9t09_04bbaba_odBoxOk 2
      ⟨19289, 20313, 512, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_435 :
    m9t09_04bbaba_odBoxOk 2
      ⟨20313, 21337, 512, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_436 :
    m9t09_04bbaba_odBoxOk 2
      ⟨21337, 22361, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_437 :
    m9t09_04bbaba_odBoxOk 2
      ⟨22361, 23385, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_438 :
    m9t09_04bbaba_odBoxOk 2
      ⟨23385, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      1030 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      3 1 (m9t09_04bbaba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_59 <|
  hr
private theorem m9t09_04bbaba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      2139 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      1030 256 (m9t09_04bbaba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_119 <|
  hr
private theorem m9t09_04bbaba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      2325 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      2139 512 (m9t09_04bbaba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_179 <|
  hr
private theorem m9t09_04bbaba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      2565 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      2325 512 (m9t09_04bbaba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_239 <|
  hr
private theorem m9t09_04bbaba_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      3097 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      2565 512 (m9t09_04bbaba_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_299 <|
  hr
private theorem m9t09_04bbaba_od2_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      4249 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      3097 512 (m9t09_04bbaba_od2_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_359 <|
  hr
private theorem m9t09_04bbaba_od2_ok_s6 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      12121 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      4249 512 (m9t09_04bbaba_od2_boxes_c6 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_377 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_378 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_379 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_380 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_381 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_382 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_383 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_384 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_385 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_386 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_387 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_388 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_389 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_390 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_391 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_392 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_393 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_394 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_395 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_396 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_397 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_398 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_399 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_400 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_401 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_402 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_403 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_404 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_405 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_406 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_407 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_408 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_409 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_410 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_411 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_412 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_413 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_414 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_415 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_416 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_417 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_418 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_419 <|
  hr
private theorem m9t09_04bbaba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      12121 512 m9t09_04bbaba_od2_boxes_c7 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_420 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_421 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_422 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_423 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_424 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_425 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_426 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_427 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_428 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_429 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_430 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_431 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_432 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_433 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_434 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_435 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_436 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_437 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaba_od2_438 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_04bbaba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2
      48 1
      3 1 m9t09_04bbaba_od2_boxes = true :=
  m9t09_04bbaba_od2_ok_s0 <|
  m9t09_04bbaba_od2_ok_s1 <|
  m9t09_04bbaba_od2_ok_s2 <|
  m9t09_04bbaba_od2_ok_s3 <|
  m9t09_04bbaba_od2_ok_s4 <|
  m9t09_04bbaba_od2_ok_s5 <|
  m9t09_04bbaba_od2_ok_s6 <|
  m9t09_04bbaba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
