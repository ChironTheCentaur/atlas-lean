/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB05baCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.517]x[1.380313,1.381094]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9abb_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_05ba_od2_0 :
    m9abb_05ba_odBoxOk 2
      ⟨24, 25, 8, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_1 :
    m9abb_05ba_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_2 :
    m9abb_05ba_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_3 :
    m9abb_05ba_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_4 :
    m9abb_05ba_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_5 :
    m9abb_05ba_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_6 :
    m9abb_05ba_odBoxOk 2
      ⟨55, 56, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_7 :
    m9abb_05ba_odBoxOk 2
      ⟨112, 113, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_8 :
    m9abb_05ba_odBoxOk 2
      ⟨113, 114, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_9 :
    m9abb_05ba_odBoxOk 2
      ⟨114, 115, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_10 :
    m9abb_05ba_odBoxOk 2
      ⟨115, 116, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_11 :
    m9abb_05ba_odBoxOk 2
      ⟨116, 117, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_12 :
    m9abb_05ba_odBoxOk 2
      ⟨234, 235, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_13 :
    m9abb_05ba_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_14 :
    m9abb_05ba_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_15 :
    m9abb_05ba_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_16 :
    m9abb_05ba_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_17 :
    m9abb_05ba_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_18 :
    m9abb_05ba_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_19 :
    m9abb_05ba_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_20 :
    m9abb_05ba_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_21 :
    m9abb_05ba_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_22 :
    m9abb_05ba_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_23 :
    m9abb_05ba_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_24 :
    m9abb_05ba_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_25 :
    m9abb_05ba_odBoxOk 2
      ⟨247, 248, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_26 :
    m9abb_05ba_odBoxOk 2
      ⟨496, 497, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_27 :
    m9abb_05ba_odBoxOk 2
      ⟨497, 498, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_28 :
    m9abb_05ba_odBoxOk 2
      ⟨498, 499, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_29 :
    m9abb_05ba_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_30 :
    m9abb_05ba_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_31 :
    m9abb_05ba_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_32 :
    m9abb_05ba_odBoxOk 2
      ⟨502, 503, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_33 :
    m9abb_05ba_odBoxOk 2
      ⟨503, 504, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_34 :
    m9abb_05ba_odBoxOk 2
      ⟨504, 505, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_35 :
    m9abb_05ba_odBoxOk 2
      ⟨505, 506, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_36 :
    m9abb_05ba_odBoxOk 2
      ⟨506, 507, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_37 :
    m9abb_05ba_odBoxOk 2
      ⟨507, 508, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_38 :
    m9abb_05ba_odBoxOk 2
      ⟨1016, 1017, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_39 :
    m9abb_05ba_odBoxOk 2
      ⟨1017, 1018, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_40 :
    m9abb_05ba_odBoxOk 2
      ⟨1018, 1019, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_41 :
    m9abb_05ba_odBoxOk 2
      ⟨1019, 1020, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_42 :
    m9abb_05ba_odBoxOk 2
      ⟨1020, 1021, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_43 :
    m9abb_05ba_odBoxOk 2
      ⟨1021, 1022, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_44 :
    m9abb_05ba_odBoxOk 2
      ⟨1022, 1023, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_45 :
    m9abb_05ba_odBoxOk 2
      ⟨1023, 1024, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_46 :
    m9abb_05ba_odBoxOk 2
      ⟨1024, 1025, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_47 :
    m9abb_05ba_odBoxOk 2
      ⟨1025, 1026, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_48 :
    m9abb_05ba_odBoxOk 2
      ⟨1026, 1027, 256, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_49 :
    m9abb_05ba_odBoxOk 2
      ⟨2054, 2055, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_50 :
    m9abb_05ba_odBoxOk 2
      ⟨2055, 2056, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_51 :
    m9abb_05ba_odBoxOk 2
      ⟨2056, 2057, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_52 :
    m9abb_05ba_odBoxOk 2
      ⟨2057, 2059, 512, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_53 :
    m9abb_05ba_odBoxOk 2
      ⟨2059, 2061, 512, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_54 :
    m9abb_05ba_odBoxOk 2
      ⟨2061, 2063, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_55 :
    m9abb_05ba_odBoxOk 2
      ⟨2063, 2065, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_56 :
    m9abb_05ba_odBoxOk 2
      ⟨2065, 2067, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_57 :
    m9abb_05ba_odBoxOk 2
      ⟨2067, 2069, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_58 :
    m9abb_05ba_odBoxOk 2
      ⟨2069, 2071, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_59 :
    m9abb_05ba_odBoxOk 2
      ⟨2071, 2073, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_60 :
    m9abb_05ba_odBoxOk 2
      ⟨2073, 2075, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_61 :
    m9abb_05ba_odBoxOk 2
      ⟨2075, 2077, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_62 :
    m9abb_05ba_odBoxOk 2
      ⟨2077, 2079, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_63 :
    m9abb_05ba_odBoxOk 2
      ⟨2079, 2081, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_64 :
    m9abb_05ba_odBoxOk 2
      ⟨2081, 2083, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_65 :
    m9abb_05ba_odBoxOk 2
      ⟨2083, 2085, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_66 :
    m9abb_05ba_odBoxOk 2
      ⟨2085, 2089, 512, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_67 :
    m9abb_05ba_odBoxOk 2
      ⟨2089, 2093, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_68 :
    m9abb_05ba_odBoxOk 2
      ⟨2093, 2097, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_69 :
    m9abb_05ba_odBoxOk 2
      ⟨2097, 2101, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_70 :
    m9abb_05ba_odBoxOk 2
      ⟨2101, 2105, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_71 :
    m9abb_05ba_odBoxOk 2
      ⟨2105, 2109, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_72 :
    m9abb_05ba_odBoxOk 2
      ⟨2109, 2113, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_73 :
    m9abb_05ba_odBoxOk 2
      ⟨2113, 2117, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_74 :
    m9abb_05ba_odBoxOk 2
      ⟨2117, 2121, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_75 :
    m9abb_05ba_odBoxOk 2
      ⟨2121, 2125, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_76 :
    m9abb_05ba_odBoxOk 2
      ⟨2125, 2129, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_77 :
    m9abb_05ba_odBoxOk 2
      ⟨2129, 2133, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_78 :
    m9abb_05ba_odBoxOk 2
      ⟨2133, 2137, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_79 :
    m9abb_05ba_odBoxOk 2
      ⟨2137, 2141, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_80 :
    m9abb_05ba_odBoxOk 2
      ⟨2141, 2145, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_81 :
    m9abb_05ba_odBoxOk 2
      ⟨2145, 2149, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_82 :
    m9abb_05ba_odBoxOk 2
      ⟨2149, 2153, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_83 :
    m9abb_05ba_odBoxOk 2
      ⟨2153, 2157, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_84 :
    m9abb_05ba_odBoxOk 2
      ⟨2157, 2165, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_85 :
    m9abb_05ba_odBoxOk 2
      ⟨2165, 2173, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_86 :
    m9abb_05ba_odBoxOk 2
      ⟨2173, 2181, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_87 :
    m9abb_05ba_odBoxOk 2
      ⟨2181, 2189, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_88 :
    m9abb_05ba_odBoxOk 2
      ⟨2189, 2197, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_89 :
    m9abb_05ba_odBoxOk 2
      ⟨2197, 2205, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_90 :
    m9abb_05ba_odBoxOk 2
      ⟨2205, 2213, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_91 :
    m9abb_05ba_odBoxOk 2
      ⟨2213, 2221, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_92 :
    m9abb_05ba_odBoxOk 2
      ⟨2221, 2229, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_93 :
    m9abb_05ba_odBoxOk 2
      ⟨2229, 2237, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_94 :
    m9abb_05ba_odBoxOk 2
      ⟨2237, 2245, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_95 :
    m9abb_05ba_odBoxOk 2
      ⟨2245, 2253, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_96 :
    m9abb_05ba_odBoxOk 2
      ⟨2253, 2261, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_97 :
    m9abb_05ba_odBoxOk 2
      ⟨2261, 2269, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_98 :
    m9abb_05ba_odBoxOk 2
      ⟨2269, 2277, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_99 :
    m9abb_05ba_odBoxOk 2
      ⟨2277, 2285, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_100 :
    m9abb_05ba_odBoxOk 2
      ⟨2285, 2293, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_101 :
    m9abb_05ba_odBoxOk 2
      ⟨2293, 2301, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_102 :
    m9abb_05ba_odBoxOk 2
      ⟨2301, 2309, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_103 :
    m9abb_05ba_odBoxOk 2
      ⟨2309, 2317, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_104 :
    m9abb_05ba_odBoxOk 2
      ⟨2317, 2325, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_105 :
    m9abb_05ba_odBoxOk 2
      ⟨2325, 2333, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_106 :
    m9abb_05ba_odBoxOk 2
      ⟨2333, 2341, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_107 :
    m9abb_05ba_odBoxOk 2
      ⟨2341, 2349, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_108 :
    m9abb_05ba_odBoxOk 2
      ⟨2349, 2357, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_109 :
    m9abb_05ba_odBoxOk 2
      ⟨2357, 2365, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_110 :
    m9abb_05ba_odBoxOk 2
      ⟨2365, 2373, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_111 :
    m9abb_05ba_odBoxOk 2
      ⟨2373, 2381, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_112 :
    m9abb_05ba_odBoxOk 2
      ⟨2381, 2389, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_113 :
    m9abb_05ba_odBoxOk 2
      ⟨2389, 2397, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_114 :
    m9abb_05ba_odBoxOk 2
      ⟨2397, 2405, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_115 :
    m9abb_05ba_odBoxOk 2
      ⟨2405, 2413, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_116 :
    m9abb_05ba_odBoxOk 2
      ⟨2413, 2421, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_117 :
    m9abb_05ba_odBoxOk 2
      ⟨2421, 2429, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_118 :
    m9abb_05ba_odBoxOk 2
      ⟨2429, 2437, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_119 :
    m9abb_05ba_odBoxOk 2
      ⟨2437, 2445, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_120 :
    m9abb_05ba_odBoxOk 2
      ⟨2445, 2453, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_121 :
    m9abb_05ba_odBoxOk 2
      ⟨2453, 2461, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_122 :
    m9abb_05ba_odBoxOk 2
      ⟨2461, 2469, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_123 :
    m9abb_05ba_odBoxOk 2
      ⟨2469, 2477, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_124 :
    m9abb_05ba_odBoxOk 2
      ⟨2477, 2485, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_125 :
    m9abb_05ba_odBoxOk 2
      ⟨2485, 2493, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_126 :
    m9abb_05ba_odBoxOk 2
      ⟨2493, 2501, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_127 :
    m9abb_05ba_odBoxOk 2
      ⟨2501, 2509, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_128 :
    m9abb_05ba_odBoxOk 2
      ⟨2509, 2517, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_129 :
    m9abb_05ba_odBoxOk 2
      ⟨2517, 2525, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_130 :
    m9abb_05ba_odBoxOk 2
      ⟨2525, 2533, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_131 :
    m9abb_05ba_odBoxOk 2
      ⟨2533, 2541, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_132 :
    m9abb_05ba_odBoxOk 2
      ⟨2541, 2549, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_133 :
    m9abb_05ba_odBoxOk 2
      ⟨2549, 2557, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_134 :
    m9abb_05ba_odBoxOk 2
      ⟨2557, 2565, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_135 :
    m9abb_05ba_odBoxOk 2
      ⟨2565, 2573, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_136 :
    m9abb_05ba_odBoxOk 2
      ⟨2573, 2581, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_137 :
    m9abb_05ba_odBoxOk 2
      ⟨2581, 2589, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_138 :
    m9abb_05ba_odBoxOk 2
      ⟨2589, 2597, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_139 :
    m9abb_05ba_odBoxOk 2
      ⟨2597, 2605, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_140 :
    m9abb_05ba_odBoxOk 2
      ⟨2605, 2613, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_141 :
    m9abb_05ba_odBoxOk 2
      ⟨2613, 2621, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_142 :
    m9abb_05ba_odBoxOk 2
      ⟨2621, 2629, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_143 :
    m9abb_05ba_odBoxOk 2
      ⟨2629, 2637, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_144 :
    m9abb_05ba_odBoxOk 2
      ⟨2637, 2645, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_145 :
    m9abb_05ba_odBoxOk 2
      ⟨2645, 2653, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_146 :
    m9abb_05ba_odBoxOk 2
      ⟨2653, 2661, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_147 :
    m9abb_05ba_odBoxOk 2
      ⟨2661, 2669, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_148 :
    m9abb_05ba_odBoxOk 2
      ⟨2669, 2677, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_149 :
    m9abb_05ba_odBoxOk 2
      ⟨2677, 2685, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_150 :
    m9abb_05ba_odBoxOk 2
      ⟨2685, 2693, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_151 :
    m9abb_05ba_odBoxOk 2
      ⟨2693, 2701, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_152 :
    m9abb_05ba_odBoxOk 2
      ⟨2701, 2709, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_153 :
    m9abb_05ba_odBoxOk 2
      ⟨2709, 2717, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_154 :
    m9abb_05ba_odBoxOk 2
      ⟨2717, 2725, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_155 :
    m9abb_05ba_odBoxOk 2
      ⟨2725, 2733, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_156 :
    m9abb_05ba_odBoxOk 2
      ⟨2733, 2741, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_157 :
    m9abb_05ba_odBoxOk 2
      ⟨2741, 2749, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_158 :
    m9abb_05ba_odBoxOk 2
      ⟨2749, 2757, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_159 :
    m9abb_05ba_odBoxOk 2
      ⟨2757, 2765, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_160 :
    m9abb_05ba_odBoxOk 2
      ⟨2765, 2773, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_161 :
    m9abb_05ba_odBoxOk 2
      ⟨2773, 2781, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_162 :
    m9abb_05ba_odBoxOk 2
      ⟨2781, 2789, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_163 :
    m9abb_05ba_odBoxOk 2
      ⟨2789, 2797, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_164 :
    m9abb_05ba_odBoxOk 2
      ⟨2797, 2805, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_165 :
    m9abb_05ba_odBoxOk 2
      ⟨2805, 2813, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_166 :
    m9abb_05ba_odBoxOk 2
      ⟨2813, 2821, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_167 :
    m9abb_05ba_odBoxOk 2
      ⟨2821, 2829, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_168 :
    m9abb_05ba_odBoxOk 2
      ⟨2829, 2837, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_169 :
    m9abb_05ba_odBoxOk 2
      ⟨2837, 2845, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_170 :
    m9abb_05ba_odBoxOk 2
      ⟨2845, 2853, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_171 :
    m9abb_05ba_odBoxOk 2
      ⟨2853, 2861, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_172 :
    m9abb_05ba_odBoxOk 2
      ⟨2861, 2869, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_173 :
    m9abb_05ba_odBoxOk 2
      ⟨2869, 2877, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_174 :
    m9abb_05ba_odBoxOk 2
      ⟨2877, 2885, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_175 :
    m9abb_05ba_odBoxOk 2
      ⟨2885, 2893, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_176 :
    m9abb_05ba_odBoxOk 2
      ⟨2893, 2901, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_177 :
    m9abb_05ba_odBoxOk 2
      ⟨2901, 2909, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_178 :
    m9abb_05ba_odBoxOk 2
      ⟨2909, 2917, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_179 :
    m9abb_05ba_odBoxOk 2
      ⟨2917, 2925, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_180 :
    m9abb_05ba_odBoxOk 2
      ⟨2925, 2933, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_181 :
    m9abb_05ba_odBoxOk 2
      ⟨2933, 2941, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_182 :
    m9abb_05ba_odBoxOk 2
      ⟨2941, 2949, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_183 :
    m9abb_05ba_odBoxOk 2
      ⟨2949, 2957, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_184 :
    m9abb_05ba_odBoxOk 2
      ⟨2957, 2965, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_185 :
    m9abb_05ba_odBoxOk 2
      ⟨2965, 2973, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_186 :
    m9abb_05ba_odBoxOk 2
      ⟨2973, 2981, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_187 :
    m9abb_05ba_odBoxOk 2
      ⟨2981, 2989, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_188 :
    m9abb_05ba_odBoxOk 2
      ⟨2989, 2997, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_189 :
    m9abb_05ba_odBoxOk 2
      ⟨2997, 3005, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_190 :
    m9abb_05ba_odBoxOk 2
      ⟨3005, 3013, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_191 :
    m9abb_05ba_odBoxOk 2
      ⟨3013, 3021, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_192 :
    m9abb_05ba_odBoxOk 2
      ⟨3021, 3029, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_193 :
    m9abb_05ba_odBoxOk 2
      ⟨3029, 3037, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_194 :
    m9abb_05ba_odBoxOk 2
      ⟨3037, 3045, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_195 :
    m9abb_05ba_odBoxOk 2
      ⟨3045, 3053, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_196 :
    m9abb_05ba_odBoxOk 2
      ⟨3053, 3061, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_197 :
    m9abb_05ba_odBoxOk 2
      ⟨3061, 3069, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_198 :
    m9abb_05ba_odBoxOk 2
      ⟨3069, 3077, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_199 :
    m9abb_05ba_odBoxOk 2
      ⟨3077, 3085, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_200 :
    m9abb_05ba_odBoxOk 2
      ⟨3085, 3093, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_201 :
    m9abb_05ba_odBoxOk 2
      ⟨3093, 3101, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_202 :
    m9abb_05ba_odBoxOk 2
      ⟨3101, 3109, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_203 :
    m9abb_05ba_odBoxOk 2
      ⟨3109, 3117, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_204 :
    m9abb_05ba_odBoxOk 2
      ⟨3117, 3125, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_205 :
    m9abb_05ba_odBoxOk 2
      ⟨3125, 3133, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_206 :
    m9abb_05ba_odBoxOk 2
      ⟨3133, 3141, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_207 :
    m9abb_05ba_odBoxOk 2
      ⟨3141, 3149, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_208 :
    m9abb_05ba_odBoxOk 2
      ⟨3149, 3165, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_209 :
    m9abb_05ba_odBoxOk 2
      ⟨3165, 3181, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_210 :
    m9abb_05ba_odBoxOk 2
      ⟨3181, 3197, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_211 :
    m9abb_05ba_odBoxOk 2
      ⟨3197, 3213, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_212 :
    m9abb_05ba_odBoxOk 2
      ⟨3213, 3229, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_213 :
    m9abb_05ba_odBoxOk 2
      ⟨3229, 3245, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_214 :
    m9abb_05ba_odBoxOk 2
      ⟨3245, 3261, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_215 :
    m9abb_05ba_odBoxOk 2
      ⟨3261, 3277, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_216 :
    m9abb_05ba_odBoxOk 2
      ⟨3277, 3293, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_217 :
    m9abb_05ba_odBoxOk 2
      ⟨3293, 3309, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_218 :
    m9abb_05ba_odBoxOk 2
      ⟨3309, 3325, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_219 :
    m9abb_05ba_odBoxOk 2
      ⟨3325, 3341, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_220 :
    m9abb_05ba_odBoxOk 2
      ⟨3341, 3357, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_221 :
    m9abb_05ba_odBoxOk 2
      ⟨3357, 3373, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_222 :
    m9abb_05ba_odBoxOk 2
      ⟨3373, 3389, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_223 :
    m9abb_05ba_odBoxOk 2
      ⟨3389, 3405, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_224 :
    m9abb_05ba_odBoxOk 2
      ⟨3405, 3421, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_225 :
    m9abb_05ba_odBoxOk 2
      ⟨3421, 3437, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_226 :
    m9abb_05ba_odBoxOk 2
      ⟨3437, 3453, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_227 :
    m9abb_05ba_odBoxOk 2
      ⟨3453, 3469, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_228 :
    m9abb_05ba_odBoxOk 2
      ⟨3469, 3485, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_229 :
    m9abb_05ba_odBoxOk 2
      ⟨3485, 3501, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_230 :
    m9abb_05ba_odBoxOk 2
      ⟨3501, 3517, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_231 :
    m9abb_05ba_odBoxOk 2
      ⟨3517, 3533, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_232 :
    m9abb_05ba_odBoxOk 2
      ⟨3533, 3549, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_233 :
    m9abb_05ba_odBoxOk 2
      ⟨3549, 3565, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_234 :
    m9abb_05ba_odBoxOk 2
      ⟨3565, 3581, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_235 :
    m9abb_05ba_odBoxOk 2
      ⟨3581, 3597, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_236 :
    m9abb_05ba_odBoxOk 2
      ⟨3597, 3613, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_237 :
    m9abb_05ba_odBoxOk 2
      ⟨3613, 3629, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_238 :
    m9abb_05ba_odBoxOk 2
      ⟨3629, 3645, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_239 :
    m9abb_05ba_odBoxOk 2
      ⟨3645, 3661, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_240 :
    m9abb_05ba_odBoxOk 2
      ⟨3661, 3677, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_241 :
    m9abb_05ba_odBoxOk 2
      ⟨3677, 3709, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_242 :
    m9abb_05ba_odBoxOk 2
      ⟨3709, 3741, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_243 :
    m9abb_05ba_odBoxOk 2
      ⟨3741, 3773, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_244 :
    m9abb_05ba_odBoxOk 2
      ⟨3773, 3805, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_245 :
    m9abb_05ba_odBoxOk 2
      ⟨3805, 3837, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_246 :
    m9abb_05ba_odBoxOk 2
      ⟨3837, 3869, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_247 :
    m9abb_05ba_odBoxOk 2
      ⟨3869, 3901, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_248 :
    m9abb_05ba_odBoxOk 2
      ⟨3901, 3933, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_249 :
    m9abb_05ba_odBoxOk 2
      ⟨3933, 3965, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_250 :
    m9abb_05ba_odBoxOk 2
      ⟨3965, 3997, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_251 :
    m9abb_05ba_odBoxOk 2
      ⟨3997, 4029, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_252 :
    m9abb_05ba_odBoxOk 2
      ⟨4029, 4061, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_253 :
    m9abb_05ba_odBoxOk 2
      ⟨4061, 4093, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_254 :
    m9abb_05ba_odBoxOk 2
      ⟨4093, 4125, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_255 :
    m9abb_05ba_odBoxOk 2
      ⟨4125, 4157, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_256 :
    m9abb_05ba_odBoxOk 2
      ⟨4157, 4189, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_257 :
    m9abb_05ba_odBoxOk 2
      ⟨4189, 4221, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_258 :
    m9abb_05ba_odBoxOk 2
      ⟨4221, 4253, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_259 :
    m9abb_05ba_odBoxOk 2
      ⟨4253, 4285, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_260 :
    m9abb_05ba_odBoxOk 2
      ⟨4285, 4317, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_261 :
    m9abb_05ba_odBoxOk 2
      ⟨4317, 4381, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_262 :
    m9abb_05ba_odBoxOk 2
      ⟨4381, 4445, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_263 :
    m9abb_05ba_odBoxOk 2
      ⟨4445, 4509, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_264 :
    m9abb_05ba_odBoxOk 2
      ⟨4509, 4573, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_265 :
    m9abb_05ba_odBoxOk 2
      ⟨4573, 4637, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_266 :
    m9abb_05ba_odBoxOk 2
      ⟨4637, 4701, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_267 :
    m9abb_05ba_odBoxOk 2
      ⟨4701, 4765, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_268 :
    m9abb_05ba_odBoxOk 2
      ⟨4765, 4829, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_269 :
    m9abb_05ba_odBoxOk 2
      ⟨4829, 4893, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_270 :
    m9abb_05ba_odBoxOk 2
      ⟨4893, 4957, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_271 :
    m9abb_05ba_odBoxOk 2
      ⟨4957, 5021, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_272 :
    m9abb_05ba_odBoxOk 2
      ⟨5021, 5085, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_273 :
    m9abb_05ba_odBoxOk 2
      ⟨5085, 5149, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_274 :
    m9abb_05ba_odBoxOk 2
      ⟨5149, 5213, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_275 :
    m9abb_05ba_odBoxOk 2
      ⟨5213, 5277, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_276 :
    m9abb_05ba_odBoxOk 2
      ⟨5277, 5341, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_277 :
    m9abb_05ba_odBoxOk 2
      ⟨5341, 5405, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_278 :
    m9abb_05ba_odBoxOk 2
      ⟨5405, 5533, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_279 :
    m9abb_05ba_odBoxOk 2
      ⟨5533, 5661, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_280 :
    m9abb_05ba_odBoxOk 2
      ⟨5661, 5789, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_281 :
    m9abb_05ba_odBoxOk 2
      ⟨5789, 5917, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_282 :
    m9abb_05ba_odBoxOk 2
      ⟨5917, 6045, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_283 :
    m9abb_05ba_odBoxOk 2
      ⟨6045, 6173, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_284 :
    m9abb_05ba_odBoxOk 2
      ⟨6173, 6301, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_285 :
    m9abb_05ba_odBoxOk 2
      ⟨6301, 6429, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_286 :
    m9abb_05ba_odBoxOk 2
      ⟨6429, 6557, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_287 :
    m9abb_05ba_odBoxOk 2
      ⟨6557, 6685, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_288 :
    m9abb_05ba_odBoxOk 2
      ⟨6685, 6813, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_289 :
    m9abb_05ba_odBoxOk 2
      ⟨6813, 6941, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_290 :
    m9abb_05ba_odBoxOk 2
      ⟨6941, 7069, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_291 :
    m9abb_05ba_odBoxOk 2
      ⟨7069, 7197, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_292 :
    m9abb_05ba_odBoxOk 2
      ⟨7197, 7325, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_293 :
    m9abb_05ba_odBoxOk 2
      ⟨7325, 7453, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_294 :
    m9abb_05ba_odBoxOk 2
      ⟨7453, 7581, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_295 :
    m9abb_05ba_odBoxOk 2
      ⟨7581, 7837, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_296 :
    m9abb_05ba_odBoxOk 2
      ⟨7837, 8093, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_297 :
    m9abb_05ba_odBoxOk 2
      ⟨8093, 8349, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_298 :
    m9abb_05ba_odBoxOk 2
      ⟨8349, 8605, 512, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_299 :
    m9abb_05ba_odBoxOk 2
      ⟨8605, 8861, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_300 :
    m9abb_05ba_odBoxOk 2
      ⟨8861, 9117, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_301 :
    m9abb_05ba_odBoxOk 2
      ⟨9117, 9373, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_302 :
    m9abb_05ba_odBoxOk 2
      ⟨9373, 9629, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_303 :
    m9abb_05ba_odBoxOk 2
      ⟨9629, 9885, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_304 :
    m9abb_05ba_odBoxOk 2
      ⟨9885, 10141, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_305 :
    m9abb_05ba_odBoxOk 2
      ⟨10141, 10397, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_306 :
    m9abb_05ba_odBoxOk 2
      ⟨10397, 10653, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_307 :
    m9abb_05ba_odBoxOk 2
      ⟨10653, 10909, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_308 :
    m9abb_05ba_odBoxOk 2
      ⟨10909, 11165, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_309 :
    m9abb_05ba_odBoxOk 2
      ⟨11165, 11421, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_310 :
    m9abb_05ba_odBoxOk 2
      ⟨11421, 11933, 512, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_311 :
    m9abb_05ba_odBoxOk 2
      ⟨11933, 12445, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_312 :
    m9abb_05ba_odBoxOk 2
      ⟨12445, 12957, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_313 :
    m9abb_05ba_odBoxOk 2
      ⟨12957, 13469, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_314 :
    m9abb_05ba_odBoxOk 2
      ⟨13469, 13981, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_315 :
    m9abb_05ba_odBoxOk 2
      ⟨13981, 14493, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_316 :
    m9abb_05ba_odBoxOk 2
      ⟨14493, 15005, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_317 :
    m9abb_05ba_odBoxOk 2
      ⟨15005, 15517, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_318 :
    m9abb_05ba_odBoxOk 2
      ⟨15517, 16029, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_319 :
    m9abb_05ba_odBoxOk 2
      ⟨16029, 16541, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_320 :
    m9abb_05ba_odBoxOk 2
      ⟨16541, 17053, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_321 :
    m9abb_05ba_odBoxOk 2
      ⟨17053, 17565, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_322 :
    m9abb_05ba_odBoxOk 2
      ⟨17565, 18077, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_323 :
    m9abb_05ba_odBoxOk 2
      ⟨18077, 19101, 512, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_324 :
    m9abb_05ba_odBoxOk 2
      ⟨19101, 20125, 512, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_325 :
    m9abb_05ba_odBoxOk 2
      ⟨20125, 21149, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_326 :
    m9abb_05ba_odBoxOk 2
      ⟨21149, 22173, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_327 :
    m9abb_05ba_odBoxOk 2
      ⟨22173, 23197, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_328 :
    m9abb_05ba_odBoxOk 2
      ⟨23197, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 2
      48 1
      2073 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 2
      48 1
      3 1 (m9abb_05ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_59 <|
  hr
private theorem m9abb_05ba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 2
      48 1
      2445 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 2
      48 1
      2073 512 (m9abb_05ba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_119 <|
  hr
private theorem m9abb_05ba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 2
      48 1
      2925 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 2
      48 1
      2445 512 (m9abb_05ba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_179 <|
  hr
private theorem m9abb_05ba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 2
      48 1
      3661 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 2
      48 1
      2925 512 (m9abb_05ba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_239 <|
  hr
private theorem m9abb_05ba_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 2
      48 1
      8861 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 2
      48 1
      3661 512 (m9abb_05ba_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_299 <|
  hr
private theorem m9abb_05ba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 2
      48 1
      8861 512 m9abb_05ba_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05ba_od2_328 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_05ba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05ba_pPos m9abb_05ba_pNeg m9abb_05ba_pPosCol m9abb_05ba_pNegCol
      16528 16544 44170 44195 32000 2
      48 1
      3 1 m9abb_05ba_od2_boxes = true :=
  m9abb_05ba_od2_ok_s0 <|
  m9abb_05ba_od2_ok_s1 <|
  m9abb_05ba_od2_ok_s2 <|
  m9abb_05ba_od2_ok_s3 <|
  m9abb_05ba_od2_ok_s4 <|
  m9abb_05ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
