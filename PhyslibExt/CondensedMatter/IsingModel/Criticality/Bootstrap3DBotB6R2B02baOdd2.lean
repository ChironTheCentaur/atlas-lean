/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B02baCore

/-!
# Mixed Odd Chunk 2 for `[0.518225,0.5184]x[1.3975,1.39775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6r2b_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_02ba_od2_0 :
    b6r2b_02ba_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_1 :
    b6r2b_02ba_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_2 :
    b6r2b_02ba_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_3 :
    b6r2b_02ba_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_4 :
    b6r2b_02ba_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_5 :
    b6r2b_02ba_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_6 :
    b6r2b_02ba_odBoxOk 2
      ⟨55, 56, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_7 :
    b6r2b_02ba_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_8 :
    b6r2b_02ba_odBoxOk 2
      ⟨113, 114, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_9 :
    b6r2b_02ba_odBoxOk 2
      ⟨114, 115, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_10 :
    b6r2b_02ba_odBoxOk 2
      ⟨115, 116, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_11 :
    b6r2b_02ba_odBoxOk 2
      ⟨116, 117, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_12 :
    b6r2b_02ba_odBoxOk 2
      ⟨117, 118, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_13 :
    b6r2b_02ba_odBoxOk 2
      ⟨118, 119, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_14 :
    b6r2b_02ba_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_15 :
    b6r2b_02ba_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_16 :
    b6r2b_02ba_odBoxOk 2
      ⟨240, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_17 :
    b6r2b_02ba_odBoxOk 2
      ⟨241, 242, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_18 :
    b6r2b_02ba_odBoxOk 2
      ⟨242, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_19 :
    b6r2b_02ba_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_20 :
    b6r2b_02ba_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_21 :
    b6r2b_02ba_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_22 :
    b6r2b_02ba_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_23 :
    b6r2b_02ba_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_24 :
    b6r2b_02ba_odBoxOk 2
      ⟨248, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_25 :
    b6r2b_02ba_odBoxOk 2
      ⟨249, 250, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_26 :
    b6r2b_02ba_odBoxOk 2
      ⟨250, 251, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_27 :
    b6r2b_02ba_odBoxOk 2
      ⟨502, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_28 :
    b6r2b_02ba_odBoxOk 2
      ⟨503, 504, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_29 :
    b6r2b_02ba_odBoxOk 2
      ⟨504, 505, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_30 :
    b6r2b_02ba_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_31 :
    b6r2b_02ba_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_32 :
    b6r2b_02ba_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_33 :
    b6r2b_02ba_odBoxOk 2
      ⟨508, 509, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_34 :
    b6r2b_02ba_odBoxOk 2
      ⟨509, 510, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_35 :
    b6r2b_02ba_odBoxOk 2
      ⟨510, 511, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_36 :
    b6r2b_02ba_odBoxOk 2
      ⟨511, 512, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_37 :
    b6r2b_02ba_odBoxOk 2
      ⟨1024, 1025, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_38 :
    b6r2b_02ba_odBoxOk 2
      ⟨1025, 1026, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_39 :
    b6r2b_02ba_odBoxOk 2
      ⟨1026, 1027, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_40 :
    b6r2b_02ba_odBoxOk 2
      ⟨1027, 1028, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_41 :
    b6r2b_02ba_odBoxOk 2
      ⟨1028, 1029, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_42 :
    b6r2b_02ba_odBoxOk 2
      ⟨1029, 1030, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_43 :
    b6r2b_02ba_odBoxOk 2
      ⟨1030, 1031, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_44 :
    b6r2b_02ba_odBoxOk 2
      ⟨1031, 1032, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_45 :
    b6r2b_02ba_odBoxOk 2
      ⟨1032, 1033, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_46 :
    b6r2b_02ba_odBoxOk 2
      ⟨1033, 1034, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_47 :
    b6r2b_02ba_odBoxOk 2
      ⟨1034, 1035, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_48 :
    b6r2b_02ba_odBoxOk 2
      ⟨2070, 2071, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_49 :
    b6r2b_02ba_odBoxOk 2
      ⟨2071, 2072, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_50 :
    b6r2b_02ba_odBoxOk 2
      ⟨2072, 2073, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_51 :
    b6r2b_02ba_odBoxOk 2
      ⟨2073, 2074, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_52 :
    b6r2b_02ba_odBoxOk 2
      ⟨2074, 2075, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_53 :
    b6r2b_02ba_odBoxOk 2
      ⟨2075, 2076, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_54 :
    b6r2b_02ba_odBoxOk 2
      ⟨2076, 2077, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_55 :
    b6r2b_02ba_odBoxOk 2
      ⟨2077, 2079, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_56 :
    b6r2b_02ba_odBoxOk 2
      ⟨2079, 2081, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_57 :
    b6r2b_02ba_odBoxOk 2
      ⟨2081, 2083, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_58 :
    b6r2b_02ba_odBoxOk 2
      ⟨2083, 2085, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_59 :
    b6r2b_02ba_odBoxOk 2
      ⟨2085, 2087, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_60 :
    b6r2b_02ba_odBoxOk 2
      ⟨2087, 2089, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_61 :
    b6r2b_02ba_odBoxOk 2
      ⟨2089, 2091, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_62 :
    b6r2b_02ba_odBoxOk 2
      ⟨2091, 2093, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_63 :
    b6r2b_02ba_odBoxOk 2
      ⟨2093, 2095, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_64 :
    b6r2b_02ba_odBoxOk 2
      ⟨2095, 2097, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_65 :
    b6r2b_02ba_odBoxOk 2
      ⟨2097, 2099, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_66 :
    b6r2b_02ba_odBoxOk 2
      ⟨2099, 2103, 512, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_67 :
    b6r2b_02ba_odBoxOk 2
      ⟨2103, 2107, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_68 :
    b6r2b_02ba_odBoxOk 2
      ⟨2107, 2111, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_69 :
    b6r2b_02ba_odBoxOk 2
      ⟨2111, 2115, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_70 :
    b6r2b_02ba_odBoxOk 2
      ⟨2115, 2119, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_71 :
    b6r2b_02ba_odBoxOk 2
      ⟨2119, 2123, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_72 :
    b6r2b_02ba_odBoxOk 2
      ⟨2123, 2127, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_73 :
    b6r2b_02ba_odBoxOk 2
      ⟨2127, 2131, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_74 :
    b6r2b_02ba_odBoxOk 2
      ⟨2131, 2135, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_75 :
    b6r2b_02ba_odBoxOk 2
      ⟨2135, 2139, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_76 :
    b6r2b_02ba_odBoxOk 2
      ⟨2139, 2143, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_77 :
    b6r2b_02ba_odBoxOk 2
      ⟨2143, 2147, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_78 :
    b6r2b_02ba_odBoxOk 2
      ⟨2147, 2151, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_79 :
    b6r2b_02ba_odBoxOk 2
      ⟨2151, 2155, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_80 :
    b6r2b_02ba_odBoxOk 2
      ⟨2155, 2159, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_81 :
    b6r2b_02ba_odBoxOk 2
      ⟨2159, 2163, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_82 :
    b6r2b_02ba_odBoxOk 2
      ⟨2163, 2167, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_83 :
    b6r2b_02ba_odBoxOk 2
      ⟨2167, 2175, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_84 :
    b6r2b_02ba_odBoxOk 2
      ⟨2175, 2183, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_85 :
    b6r2b_02ba_odBoxOk 2
      ⟨2183, 2191, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_86 :
    b6r2b_02ba_odBoxOk 2
      ⟨2191, 2199, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_87 :
    b6r2b_02ba_odBoxOk 2
      ⟨2199, 2207, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_88 :
    b6r2b_02ba_odBoxOk 2
      ⟨2207, 2215, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_89 :
    b6r2b_02ba_odBoxOk 2
      ⟨2215, 2223, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_90 :
    b6r2b_02ba_odBoxOk 2
      ⟨2223, 2231, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_91 :
    b6r2b_02ba_odBoxOk 2
      ⟨2231, 2239, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_92 :
    b6r2b_02ba_odBoxOk 2
      ⟨2239, 2247, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_93 :
    b6r2b_02ba_odBoxOk 2
      ⟨2247, 2255, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_94 :
    b6r2b_02ba_odBoxOk 2
      ⟨2255, 2263, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_95 :
    b6r2b_02ba_odBoxOk 2
      ⟨2263, 2271, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_96 :
    b6r2b_02ba_odBoxOk 2
      ⟨2271, 2279, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_97 :
    b6r2b_02ba_odBoxOk 2
      ⟨2279, 2287, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_98 :
    b6r2b_02ba_odBoxOk 2
      ⟨2287, 2295, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_99 :
    b6r2b_02ba_odBoxOk 2
      ⟨2295, 2303, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_100 :
    b6r2b_02ba_odBoxOk 2
      ⟨2303, 2311, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_101 :
    b6r2b_02ba_odBoxOk 2
      ⟨2311, 2319, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_102 :
    b6r2b_02ba_odBoxOk 2
      ⟨2319, 2327, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_103 :
    b6r2b_02ba_odBoxOk 2
      ⟨2327, 2335, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_104 :
    b6r2b_02ba_odBoxOk 2
      ⟨2335, 2343, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_105 :
    b6r2b_02ba_odBoxOk 2
      ⟨2343, 2351, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_106 :
    b6r2b_02ba_odBoxOk 2
      ⟨2351, 2359, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_107 :
    b6r2b_02ba_odBoxOk 2
      ⟨2359, 2367, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_108 :
    b6r2b_02ba_odBoxOk 2
      ⟨2367, 2375, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_109 :
    b6r2b_02ba_odBoxOk 2
      ⟨2375, 2383, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_110 :
    b6r2b_02ba_odBoxOk 2
      ⟨2383, 2391, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_111 :
    b6r2b_02ba_odBoxOk 2
      ⟨2391, 2399, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_112 :
    b6r2b_02ba_odBoxOk 2
      ⟨2399, 2407, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_113 :
    b6r2b_02ba_odBoxOk 2
      ⟨2407, 2415, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_114 :
    b6r2b_02ba_odBoxOk 2
      ⟨2415, 2423, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_115 :
    b6r2b_02ba_odBoxOk 2
      ⟨2423, 2431, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_116 :
    b6r2b_02ba_odBoxOk 2
      ⟨2431, 2439, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_117 :
    b6r2b_02ba_odBoxOk 2
      ⟨2439, 2447, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_118 :
    b6r2b_02ba_odBoxOk 2
      ⟨2447, 2455, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_119 :
    b6r2b_02ba_odBoxOk 2
      ⟨2455, 2463, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_120 :
    b6r2b_02ba_odBoxOk 2
      ⟨2463, 2471, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_121 :
    b6r2b_02ba_odBoxOk 2
      ⟨2471, 2479, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_122 :
    b6r2b_02ba_odBoxOk 2
      ⟨2479, 2487, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_123 :
    b6r2b_02ba_odBoxOk 2
      ⟨2487, 2495, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_124 :
    b6r2b_02ba_odBoxOk 2
      ⟨2495, 2503, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_125 :
    b6r2b_02ba_odBoxOk 2
      ⟨2503, 2511, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_126 :
    b6r2b_02ba_odBoxOk 2
      ⟨2511, 2515, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_127 :
    b6r2b_02ba_odBoxOk 2
      ⟨2515, 2519, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_128 :
    b6r2b_02ba_odBoxOk 2
      ⟨2519, 2523, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_129 :
    b6r2b_02ba_odBoxOk 2
      ⟨2523, 2527, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_130 :
    b6r2b_02ba_odBoxOk 2
      ⟨2527, 2531, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_131 :
    b6r2b_02ba_odBoxOk 2
      ⟨2531, 2535, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_132 :
    b6r2b_02ba_odBoxOk 2
      ⟨2535, 2539, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_133 :
    b6r2b_02ba_odBoxOk 2
      ⟨2539, 2543, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_134 :
    b6r2b_02ba_odBoxOk 2
      ⟨2543, 2547, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_135 :
    b6r2b_02ba_odBoxOk 2
      ⟨2547, 2551, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_136 :
    b6r2b_02ba_odBoxOk 2
      ⟨2551, 2555, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_137 :
    b6r2b_02ba_odBoxOk 2
      ⟨2555, 2559, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_138 :
    b6r2b_02ba_odBoxOk 2
      ⟨2559, 2563, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_139 :
    b6r2b_02ba_odBoxOk 2
      ⟨2563, 2567, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_140 :
    b6r2b_02ba_odBoxOk 2
      ⟨2567, 2571, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_141 :
    b6r2b_02ba_odBoxOk 2
      ⟨2571, 2575, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_142 :
    b6r2b_02ba_odBoxOk 2
      ⟨2575, 2579, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_143 :
    b6r2b_02ba_odBoxOk 2
      ⟨2579, 2583, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_144 :
    b6r2b_02ba_odBoxOk 2
      ⟨2583, 2587, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_145 :
    b6r2b_02ba_odBoxOk 2
      ⟨2587, 2591, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_146 :
    b6r2b_02ba_odBoxOk 2
      ⟨2591, 2595, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_147 :
    b6r2b_02ba_odBoxOk 2
      ⟨2595, 2599, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_148 :
    b6r2b_02ba_odBoxOk 2
      ⟨2599, 2603, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_149 :
    b6r2b_02ba_odBoxOk 2
      ⟨2603, 2607, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_150 :
    b6r2b_02ba_odBoxOk 2
      ⟨2607, 2611, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_151 :
    b6r2b_02ba_odBoxOk 2
      ⟨2611, 2615, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_152 :
    b6r2b_02ba_odBoxOk 2
      ⟨2615, 2619, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_153 :
    b6r2b_02ba_odBoxOk 2
      ⟨2619, 2623, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_154 :
    b6r2b_02ba_odBoxOk 2
      ⟨2623, 2627, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_155 :
    b6r2b_02ba_odBoxOk 2
      ⟨2627, 2635, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_156 :
    b6r2b_02ba_odBoxOk 2
      ⟨2635, 2643, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_157 :
    b6r2b_02ba_odBoxOk 2
      ⟨2643, 2651, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_158 :
    b6r2b_02ba_odBoxOk 2
      ⟨2651, 2659, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_159 :
    b6r2b_02ba_odBoxOk 2
      ⟨2659, 2667, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_160 :
    b6r2b_02ba_odBoxOk 2
      ⟨2667, 2675, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_161 :
    b6r2b_02ba_odBoxOk 2
      ⟨2675, 2683, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_162 :
    b6r2b_02ba_odBoxOk 2
      ⟨2683, 2691, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_163 :
    b6r2b_02ba_odBoxOk 2
      ⟨2691, 2699, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_164 :
    b6r2b_02ba_odBoxOk 2
      ⟨2699, 2707, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_165 :
    b6r2b_02ba_odBoxOk 2
      ⟨2707, 2715, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_166 :
    b6r2b_02ba_odBoxOk 2
      ⟨2715, 2723, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_167 :
    b6r2b_02ba_odBoxOk 2
      ⟨2723, 2731, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_168 :
    b6r2b_02ba_odBoxOk 2
      ⟨2731, 2739, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_169 :
    b6r2b_02ba_odBoxOk 2
      ⟨2739, 2747, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_170 :
    b6r2b_02ba_odBoxOk 2
      ⟨2747, 2755, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_171 :
    b6r2b_02ba_odBoxOk 2
      ⟨2755, 2763, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_172 :
    b6r2b_02ba_odBoxOk 2
      ⟨2763, 2771, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_173 :
    b6r2b_02ba_odBoxOk 2
      ⟨2771, 2779, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_174 :
    b6r2b_02ba_odBoxOk 2
      ⟨2779, 2787, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_175 :
    b6r2b_02ba_odBoxOk 2
      ⟨2787, 2795, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_176 :
    b6r2b_02ba_odBoxOk 2
      ⟨2795, 2803, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_177 :
    b6r2b_02ba_odBoxOk 2
      ⟨2803, 2811, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_178 :
    b6r2b_02ba_odBoxOk 2
      ⟨2811, 2819, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_179 :
    b6r2b_02ba_odBoxOk 2
      ⟨2819, 2827, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_180 :
    b6r2b_02ba_odBoxOk 2
      ⟨2827, 2835, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_181 :
    b6r2b_02ba_odBoxOk 2
      ⟨2835, 2843, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_182 :
    b6r2b_02ba_odBoxOk 2
      ⟨2843, 2851, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_183 :
    b6r2b_02ba_odBoxOk 2
      ⟨2851, 2859, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_184 :
    b6r2b_02ba_odBoxOk 2
      ⟨2859, 2867, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_185 :
    b6r2b_02ba_odBoxOk 2
      ⟨2867, 2875, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_186 :
    b6r2b_02ba_odBoxOk 2
      ⟨2875, 2883, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_187 :
    b6r2b_02ba_odBoxOk 2
      ⟨2883, 2891, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_188 :
    b6r2b_02ba_odBoxOk 2
      ⟨2891, 2899, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_189 :
    b6r2b_02ba_odBoxOk 2
      ⟨2899, 2907, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_190 :
    b6r2b_02ba_odBoxOk 2
      ⟨2907, 2915, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_191 :
    b6r2b_02ba_odBoxOk 2
      ⟨2915, 2923, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_192 :
    b6r2b_02ba_odBoxOk 2
      ⟨2923, 2931, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_193 :
    b6r2b_02ba_odBoxOk 2
      ⟨2931, 2939, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_194 :
    b6r2b_02ba_odBoxOk 2
      ⟨2939, 2955, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_195 :
    b6r2b_02ba_odBoxOk 2
      ⟨2955, 2971, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_196 :
    b6r2b_02ba_odBoxOk 2
      ⟨2971, 2987, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_197 :
    b6r2b_02ba_odBoxOk 2
      ⟨2987, 3003, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_198 :
    b6r2b_02ba_odBoxOk 2
      ⟨3003, 3019, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_199 :
    b6r2b_02ba_odBoxOk 2
      ⟨3019, 3035, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_200 :
    b6r2b_02ba_odBoxOk 2
      ⟨3035, 3051, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_201 :
    b6r2b_02ba_odBoxOk 2
      ⟨3051, 3067, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_202 :
    b6r2b_02ba_odBoxOk 2
      ⟨3067, 3083, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_203 :
    b6r2b_02ba_odBoxOk 2
      ⟨3083, 3099, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_204 :
    b6r2b_02ba_odBoxOk 2
      ⟨3099, 3115, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_205 :
    b6r2b_02ba_odBoxOk 2
      ⟨3115, 3131, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_206 :
    b6r2b_02ba_odBoxOk 2
      ⟨3131, 3147, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_207 :
    b6r2b_02ba_odBoxOk 2
      ⟨3147, 3163, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_208 :
    b6r2b_02ba_odBoxOk 2
      ⟨3163, 3179, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_209 :
    b6r2b_02ba_odBoxOk 2
      ⟨3179, 3195, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_210 :
    b6r2b_02ba_odBoxOk 2
      ⟨3195, 3211, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_211 :
    b6r2b_02ba_odBoxOk 2
      ⟨3211, 3227, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_212 :
    b6r2b_02ba_odBoxOk 2
      ⟨3227, 3243, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_213 :
    b6r2b_02ba_odBoxOk 2
      ⟨3243, 3259, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_214 :
    b6r2b_02ba_odBoxOk 2
      ⟨3259, 3275, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_215 :
    b6r2b_02ba_odBoxOk 2
      ⟨3275, 3291, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_216 :
    b6r2b_02ba_odBoxOk 2
      ⟨3291, 3307, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_217 :
    b6r2b_02ba_odBoxOk 2
      ⟨3307, 3323, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_218 :
    b6r2b_02ba_odBoxOk 2
      ⟨3323, 3339, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_219 :
    b6r2b_02ba_odBoxOk 2
      ⟨3339, 3355, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_220 :
    b6r2b_02ba_odBoxOk 2
      ⟨3355, 3371, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_221 :
    b6r2b_02ba_odBoxOk 2
      ⟨3371, 3387, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_222 :
    b6r2b_02ba_odBoxOk 2
      ⟨3387, 3403, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_223 :
    b6r2b_02ba_odBoxOk 2
      ⟨3403, 3419, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_224 :
    b6r2b_02ba_odBoxOk 2
      ⟨3419, 3435, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_225 :
    b6r2b_02ba_odBoxOk 2
      ⟨3435, 3451, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_226 :
    b6r2b_02ba_odBoxOk 2
      ⟨3451, 3467, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_227 :
    b6r2b_02ba_odBoxOk 2
      ⟨3467, 3483, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_228 :
    b6r2b_02ba_odBoxOk 2
      ⟨3483, 3499, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_229 :
    b6r2b_02ba_odBoxOk 2
      ⟨3499, 3515, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_230 :
    b6r2b_02ba_odBoxOk 2
      ⟨3515, 3531, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_231 :
    b6r2b_02ba_odBoxOk 2
      ⟨3531, 3547, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_232 :
    b6r2b_02ba_odBoxOk 2
      ⟨3547, 3563, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_233 :
    b6r2b_02ba_odBoxOk 2
      ⟨3563, 3579, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_234 :
    b6r2b_02ba_odBoxOk 2
      ⟨3579, 3595, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_235 :
    b6r2b_02ba_odBoxOk 2
      ⟨3595, 3611, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_236 :
    b6r2b_02ba_odBoxOk 2
      ⟨3611, 3643, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_237 :
    b6r2b_02ba_odBoxOk 2
      ⟨3643, 3675, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_238 :
    b6r2b_02ba_odBoxOk 2
      ⟨3675, 3707, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_239 :
    b6r2b_02ba_odBoxOk 2
      ⟨3707, 3739, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_240 :
    b6r2b_02ba_odBoxOk 2
      ⟨3739, 3771, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_241 :
    b6r2b_02ba_odBoxOk 2
      ⟨3771, 3803, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_242 :
    b6r2b_02ba_odBoxOk 2
      ⟨3803, 3835, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_243 :
    b6r2b_02ba_odBoxOk 2
      ⟨3835, 3867, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_244 :
    b6r2b_02ba_odBoxOk 2
      ⟨3867, 3899, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_245 :
    b6r2b_02ba_odBoxOk 2
      ⟨3899, 3931, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_246 :
    b6r2b_02ba_odBoxOk 2
      ⟨3931, 3963, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_247 :
    b6r2b_02ba_odBoxOk 2
      ⟨3963, 3995, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_248 :
    b6r2b_02ba_odBoxOk 2
      ⟨3995, 4027, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_249 :
    b6r2b_02ba_odBoxOk 2
      ⟨4027, 4059, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_250 :
    b6r2b_02ba_odBoxOk 2
      ⟨4059, 4091, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_251 :
    b6r2b_02ba_odBoxOk 2
      ⟨4091, 4123, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_252 :
    b6r2b_02ba_odBoxOk 2
      ⟨4123, 4155, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_253 :
    b6r2b_02ba_odBoxOk 2
      ⟨4155, 4187, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_254 :
    b6r2b_02ba_odBoxOk 2
      ⟨4187, 4219, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_255 :
    b6r2b_02ba_odBoxOk 2
      ⟨4219, 4283, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_256 :
    b6r2b_02ba_odBoxOk 2
      ⟨4283, 4347, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_257 :
    b6r2b_02ba_odBoxOk 2
      ⟨4347, 4411, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_258 :
    b6r2b_02ba_odBoxOk 2
      ⟨4411, 4475, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_259 :
    b6r2b_02ba_odBoxOk 2
      ⟨4475, 4539, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_260 :
    b6r2b_02ba_odBoxOk 2
      ⟨4539, 4603, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_261 :
    b6r2b_02ba_odBoxOk 2
      ⟨4603, 4667, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_262 :
    b6r2b_02ba_odBoxOk 2
      ⟨4667, 4731, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_263 :
    b6r2b_02ba_odBoxOk 2
      ⟨4731, 4795, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_264 :
    b6r2b_02ba_odBoxOk 2
      ⟨4795, 4859, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_265 :
    b6r2b_02ba_odBoxOk 2
      ⟨4859, 4923, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_266 :
    b6r2b_02ba_odBoxOk 2
      ⟨4923, 4987, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_267 :
    b6r2b_02ba_odBoxOk 2
      ⟨4987, 5051, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_268 :
    b6r2b_02ba_odBoxOk 2
      ⟨5051, 5115, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_269 :
    b6r2b_02ba_odBoxOk 2
      ⟨5115, 5179, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_270 :
    b6r2b_02ba_odBoxOk 2
      ⟨5179, 5307, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_271 :
    b6r2b_02ba_odBoxOk 2
      ⟨5307, 5435, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_272 :
    b6r2b_02ba_odBoxOk 2
      ⟨5435, 5563, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_273 :
    b6r2b_02ba_odBoxOk 2
      ⟨5563, 5691, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_274 :
    b6r2b_02ba_odBoxOk 2
      ⟨5691, 5819, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_275 :
    b6r2b_02ba_odBoxOk 2
      ⟨5819, 5947, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_276 :
    b6r2b_02ba_odBoxOk 2
      ⟨5947, 6075, 512, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_277 :
    b6r2b_02ba_odBoxOk 2
      ⟨6075, 6203, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_278 :
    b6r2b_02ba_odBoxOk 2
      ⟨6203, 6331, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_279 :
    b6r2b_02ba_odBoxOk 2
      ⟨6331, 6459, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_280 :
    b6r2b_02ba_odBoxOk 2
      ⟨6459, 6587, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_281 :
    b6r2b_02ba_odBoxOk 2
      ⟨6587, 6715, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_282 :
    b6r2b_02ba_odBoxOk 2
      ⟨6715, 6971, 512, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_283 :
    b6r2b_02ba_odBoxOk 2
      ⟨6971, 7227, 512, 35, 12, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_284 :
    b6r2b_02ba_odBoxOk 2
      ⟨7227, 7483, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_285 :
    b6r2b_02ba_odBoxOk 2
      ⟨7483, 7739, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_286 :
    b6r2b_02ba_odBoxOk 2
      ⟨7739, 7995, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_287 :
    b6r2b_02ba_odBoxOk 2
      ⟨7995, 8251, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_288 :
    b6r2b_02ba_odBoxOk 2
      ⟨8251, 8507, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_289 :
    b6r2b_02ba_odBoxOk 2
      ⟨8507, 8763, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_290 :
    b6r2b_02ba_odBoxOk 2
      ⟨8763, 9019, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_291 :
    b6r2b_02ba_odBoxOk 2
      ⟨9019, 9275, 512, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_292 :
    b6r2b_02ba_odBoxOk 2
      ⟨9275, 9531, 512, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_293 :
    b6r2b_02ba_odBoxOk 2
      ⟨9531, 10043, 512, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_294 :
    b6r2b_02ba_odBoxOk 2
      ⟨10043, 10555, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_295 :
    b6r2b_02ba_odBoxOk 2
      ⟨10555, 11067, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_296 :
    b6r2b_02ba_odBoxOk 2
      ⟨11067, 11579, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_297 :
    b6r2b_02ba_odBoxOk 2
      ⟨11579, 12091, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_298 :
    b6r2b_02ba_odBoxOk 2
      ⟨12091, 12603, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_299 :
    b6r2b_02ba_odBoxOk 2
      ⟨12603, 13115, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_300 :
    b6r2b_02ba_odBoxOk 2
      ⟨13115, 13627, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_301 :
    b6r2b_02ba_odBoxOk 2
      ⟨13627, 14139, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_302 :
    b6r2b_02ba_odBoxOk 2
      ⟨14139, 14651, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_303 :
    b6r2b_02ba_odBoxOk 2
      ⟨14651, 15163, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_304 :
    b6r2b_02ba_odBoxOk 2
      ⟨15163, 16187, 512, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_305 :
    b6r2b_02ba_odBoxOk 2
      ⟨16187, 17211, 512, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_306 :
    b6r2b_02ba_odBoxOk 2
      ⟨17211, 18235, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_307 :
    b6r2b_02ba_odBoxOk 2
      ⟨18235, 19259, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_308 :
    b6r2b_02ba_odBoxOk 2
      ⟨19259, 20283, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_309 :
    b6r2b_02ba_odBoxOk 2
      ⟨20283, 21307, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_310 :
    b6r2b_02ba_odBoxOk 2
      ⟨21307, 22331, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_311 :
    b6r2b_02ba_odBoxOk 2
      ⟨22331, 23355, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_312 :
    b6r2b_02ba_odBoxOk 2
      ⟨23355, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 2
      48 1
      2087 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 2
      48 1
      3 1 (b6r2b_02ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_59 <|
  hr
private theorem b6r2b_02ba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 2
      48 1
      2463 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 2
      48 1
      2087 512 (b6r2b_02ba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_119 <|
  hr
private theorem b6r2b_02ba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 2
      48 1
      2827 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 2
      48 1
      2463 512 (b6r2b_02ba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_179 <|
  hr
private theorem b6r2b_02ba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 2
      48 1
      3739 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 2
      48 1
      2827 512 (b6r2b_02ba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_239 <|
  hr
private theorem b6r2b_02ba_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 2
      48 1
      13115 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 2
      48 1
      3739 512 (b6r2b_02ba_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_299 <|
  hr
private theorem b6r2b_02ba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 2
      48 1
      13115 512 b6r2b_02ba_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od2_312 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_02ba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 2
      48 1
      3 1 b6r2b_02ba_od2_boxes = true :=
  b6r2b_02ba_od2_ok_s0 <|
  b6r2b_02ba_od2_ok_s1 <|
  b6r2b_02ba_od2_ok_s2 <|
  b6r2b_02ba_od2_ok_s3 <|
  b6r2b_02ba_od2_ok_s4 <|
  b6r2b_02ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
