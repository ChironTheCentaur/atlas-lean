/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA06baCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.517]x[1.375625,1.376406]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9aba_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_06ba_od2_0 :
    m9aba_06ba_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_1 :
    m9aba_06ba_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_2 :
    m9aba_06ba_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_3 :
    m9aba_06ba_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_4 :
    m9aba_06ba_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_5 :
    m9aba_06ba_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_6 :
    m9aba_06ba_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_7 :
    m9aba_06ba_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_8 :
    m9aba_06ba_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_9 :
    m9aba_06ba_odBoxOk 2
      ⟨114, 115, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_10 :
    m9aba_06ba_odBoxOk 2
      ⟨230, 231, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_11 :
    m9aba_06ba_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_12 :
    m9aba_06ba_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_13 :
    m9aba_06ba_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_14 :
    m9aba_06ba_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_15 :
    m9aba_06ba_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_16 :
    m9aba_06ba_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_17 :
    m9aba_06ba_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_18 :
    m9aba_06ba_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_19 :
    m9aba_06ba_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_20 :
    m9aba_06ba_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_21 :
    m9aba_06ba_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_22 :
    m9aba_06ba_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_23 :
    m9aba_06ba_odBoxOk 2
      ⟨243, 244, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_24 :
    m9aba_06ba_odBoxOk 2
      ⟨488, 489, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_25 :
    m9aba_06ba_odBoxOk 2
      ⟨489, 490, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_26 :
    m9aba_06ba_odBoxOk 2
      ⟨490, 491, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_27 :
    m9aba_06ba_odBoxOk 2
      ⟨491, 492, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_28 :
    m9aba_06ba_odBoxOk 2
      ⟨492, 493, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_29 :
    m9aba_06ba_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_30 :
    m9aba_06ba_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_31 :
    m9aba_06ba_odBoxOk 2
      ⟨495, 496, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_32 :
    m9aba_06ba_odBoxOk 2
      ⟨496, 497, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_33 :
    m9aba_06ba_odBoxOk 2
      ⟨497, 498, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_34 :
    m9aba_06ba_odBoxOk 2
      ⟨498, 499, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_35 :
    m9aba_06ba_odBoxOk 2
      ⟨499, 500, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_36 :
    m9aba_06ba_odBoxOk 2
      ⟨1000, 1001, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_37 :
    m9aba_06ba_odBoxOk 2
      ⟨1001, 1002, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_38 :
    m9aba_06ba_odBoxOk 2
      ⟨1002, 1003, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_39 :
    m9aba_06ba_odBoxOk 2
      ⟨1003, 1004, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_40 :
    m9aba_06ba_odBoxOk 2
      ⟨1004, 1005, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_41 :
    m9aba_06ba_odBoxOk 2
      ⟨1005, 1006, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_42 :
    m9aba_06ba_odBoxOk 2
      ⟨1006, 1007, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_43 :
    m9aba_06ba_odBoxOk 2
      ⟨1007, 1008, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_44 :
    m9aba_06ba_odBoxOk 2
      ⟨1008, 1009, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_45 :
    m9aba_06ba_odBoxOk 2
      ⟨1009, 1010, 256, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_46 :
    m9aba_06ba_odBoxOk 2
      ⟨2020, 2021, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_47 :
    m9aba_06ba_odBoxOk 2
      ⟨2021, 2022, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_48 :
    m9aba_06ba_odBoxOk 2
      ⟨2022, 2023, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_49 :
    m9aba_06ba_odBoxOk 2
      ⟨2023, 2024, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_50 :
    m9aba_06ba_odBoxOk 2
      ⟨2024, 2025, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_51 :
    m9aba_06ba_odBoxOk 2
      ⟨2025, 2026, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_52 :
    m9aba_06ba_odBoxOk 2
      ⟨2026, 2027, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_53 :
    m9aba_06ba_odBoxOk 2
      ⟨2027, 2028, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_54 :
    m9aba_06ba_odBoxOk 2
      ⟨2028, 2029, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_55 :
    m9aba_06ba_odBoxOk 2
      ⟨2029, 2030, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_56 :
    m9aba_06ba_odBoxOk 2
      ⟨2030, 2031, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_57 :
    m9aba_06ba_odBoxOk 2
      ⟨2031, 2032, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_58 :
    m9aba_06ba_odBoxOk 2
      ⟨2032, 2033, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_59 :
    m9aba_06ba_odBoxOk 2
      ⟨2033, 2034, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_60 :
    m9aba_06ba_odBoxOk 2
      ⟨2034, 2035, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_61 :
    m9aba_06ba_odBoxOk 2
      ⟨2035, 2037, 512, 51, 19, 2, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_62 :
    m9aba_06ba_odBoxOk 2
      ⟨2037, 2039, 512, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_63 :
    m9aba_06ba_odBoxOk 2
      ⟨2039, 2041, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_64 :
    m9aba_06ba_odBoxOk 2
      ⟨2041, 2043, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_65 :
    m9aba_06ba_odBoxOk 2
      ⟨2043, 2045, 512, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_66 :
    m9aba_06ba_odBoxOk 2
      ⟨2045, 2047, 512, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_67 :
    m9aba_06ba_odBoxOk 2
      ⟨2047, 2049, 512, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_68 :
    m9aba_06ba_odBoxOk 2
      ⟨2049, 2051, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_69 :
    m9aba_06ba_odBoxOk 2
      ⟨2051, 2053, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_70 :
    m9aba_06ba_odBoxOk 2
      ⟨2053, 2055, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_71 :
    m9aba_06ba_odBoxOk 2
      ⟨2055, 2057, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_72 :
    m9aba_06ba_odBoxOk 2
      ⟨2057, 2059, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_73 :
    m9aba_06ba_odBoxOk 2
      ⟨2059, 2061, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_74 :
    m9aba_06ba_odBoxOk 2
      ⟨2061, 2065, 512, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_75 :
    m9aba_06ba_odBoxOk 2
      ⟨2065, 2069, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_76 :
    m9aba_06ba_odBoxOk 2
      ⟨2069, 2073, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_77 :
    m9aba_06ba_odBoxOk 2
      ⟨2073, 2077, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_78 :
    m9aba_06ba_odBoxOk 2
      ⟨2077, 2081, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_79 :
    m9aba_06ba_odBoxOk 2
      ⟨2081, 2085, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_80 :
    m9aba_06ba_odBoxOk 2
      ⟨2085, 2089, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_81 :
    m9aba_06ba_odBoxOk 2
      ⟨2089, 2093, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_82 :
    m9aba_06ba_odBoxOk 2
      ⟨2093, 2097, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_83 :
    m9aba_06ba_odBoxOk 2
      ⟨2097, 2101, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_84 :
    m9aba_06ba_odBoxOk 2
      ⟨2101, 2105, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_85 :
    m9aba_06ba_odBoxOk 2
      ⟨2105, 2109, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_86 :
    m9aba_06ba_odBoxOk 2
      ⟨2109, 2113, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_87 :
    m9aba_06ba_odBoxOk 2
      ⟨2113, 2117, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_88 :
    m9aba_06ba_odBoxOk 2
      ⟨2117, 2121, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_89 :
    m9aba_06ba_odBoxOk 2
      ⟨2121, 2125, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_90 :
    m9aba_06ba_odBoxOk 2
      ⟨2125, 2129, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_91 :
    m9aba_06ba_odBoxOk 2
      ⟨2129, 2133, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_92 :
    m9aba_06ba_odBoxOk 2
      ⟨2133, 2137, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_93 :
    m9aba_06ba_odBoxOk 2
      ⟨2137, 2141, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_94 :
    m9aba_06ba_odBoxOk 2
      ⟨2141, 2145, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_95 :
    m9aba_06ba_odBoxOk 2
      ⟨2145, 2149, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_96 :
    m9aba_06ba_odBoxOk 2
      ⟨2149, 2153, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_97 :
    m9aba_06ba_odBoxOk 2
      ⟨2153, 2157, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_98 :
    m9aba_06ba_odBoxOk 2
      ⟨2157, 2161, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_99 :
    m9aba_06ba_odBoxOk 2
      ⟨2161, 2165, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_100 :
    m9aba_06ba_odBoxOk 2
      ⟨2165, 2169, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_101 :
    m9aba_06ba_odBoxOk 2
      ⟨2169, 2173, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_102 :
    m9aba_06ba_odBoxOk 2
      ⟨2173, 2177, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_103 :
    m9aba_06ba_odBoxOk 2
      ⟨2177, 2185, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_104 :
    m9aba_06ba_odBoxOk 2
      ⟨2185, 2193, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_105 :
    m9aba_06ba_odBoxOk 2
      ⟨2193, 2201, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_106 :
    m9aba_06ba_odBoxOk 2
      ⟨2201, 2209, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_107 :
    m9aba_06ba_odBoxOk 2
      ⟨2209, 2217, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_108 :
    m9aba_06ba_odBoxOk 2
      ⟨2217, 2225, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_109 :
    m9aba_06ba_odBoxOk 2
      ⟨2225, 2233, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_110 :
    m9aba_06ba_odBoxOk 2
      ⟨2233, 2241, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_111 :
    m9aba_06ba_odBoxOk 2
      ⟨2241, 2249, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_112 :
    m9aba_06ba_odBoxOk 2
      ⟨2249, 2257, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_113 :
    m9aba_06ba_odBoxOk 2
      ⟨2257, 2265, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_114 :
    m9aba_06ba_odBoxOk 2
      ⟨2265, 2273, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_115 :
    m9aba_06ba_odBoxOk 2
      ⟨2273, 2281, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_116 :
    m9aba_06ba_odBoxOk 2
      ⟨2281, 2289, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_117 :
    m9aba_06ba_odBoxOk 2
      ⟨2289, 2297, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_118 :
    m9aba_06ba_odBoxOk 2
      ⟨2297, 2305, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_119 :
    m9aba_06ba_odBoxOk 2
      ⟨2305, 2313, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_120 :
    m9aba_06ba_odBoxOk 2
      ⟨2313, 2321, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_121 :
    m9aba_06ba_odBoxOk 2
      ⟨2321, 2329, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_122 :
    m9aba_06ba_odBoxOk 2
      ⟨2329, 2337, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_123 :
    m9aba_06ba_odBoxOk 2
      ⟨2337, 2345, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_124 :
    m9aba_06ba_odBoxOk 2
      ⟨2345, 2353, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_125 :
    m9aba_06ba_odBoxOk 2
      ⟨2353, 2361, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_126 :
    m9aba_06ba_odBoxOk 2
      ⟨2361, 2369, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_127 :
    m9aba_06ba_odBoxOk 2
      ⟨2369, 2377, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_128 :
    m9aba_06ba_odBoxOk 2
      ⟨2377, 2385, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_129 :
    m9aba_06ba_odBoxOk 2
      ⟨2385, 2393, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_130 :
    m9aba_06ba_odBoxOk 2
      ⟨2393, 2401, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_131 :
    m9aba_06ba_odBoxOk 2
      ⟨2401, 2409, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_132 :
    m9aba_06ba_odBoxOk 2
      ⟨2409, 2417, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_133 :
    m9aba_06ba_odBoxOk 2
      ⟨2417, 2425, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_134 :
    m9aba_06ba_odBoxOk 2
      ⟨2425, 2433, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_135 :
    m9aba_06ba_odBoxOk 2
      ⟨2433, 2441, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_136 :
    m9aba_06ba_odBoxOk 2
      ⟨2441, 2449, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_137 :
    m9aba_06ba_odBoxOk 2
      ⟨2449, 2457, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_138 :
    m9aba_06ba_odBoxOk 2
      ⟨2457, 2465, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_139 :
    m9aba_06ba_odBoxOk 2
      ⟨2465, 2473, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_140 :
    m9aba_06ba_odBoxOk 2
      ⟨2473, 2481, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_141 :
    m9aba_06ba_odBoxOk 2
      ⟨2481, 2489, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_142 :
    m9aba_06ba_odBoxOk 2
      ⟨2489, 2497, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_143 :
    m9aba_06ba_odBoxOk 2
      ⟨2497, 2505, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_144 :
    m9aba_06ba_odBoxOk 2
      ⟨2505, 2513, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_145 :
    m9aba_06ba_odBoxOk 2
      ⟨2513, 2521, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_146 :
    m9aba_06ba_odBoxOk 2
      ⟨2521, 2529, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_147 :
    m9aba_06ba_odBoxOk 2
      ⟨2529, 2537, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_148 :
    m9aba_06ba_odBoxOk 2
      ⟨2537, 2545, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_149 :
    m9aba_06ba_odBoxOk 2
      ⟨2545, 2553, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_150 :
    m9aba_06ba_odBoxOk 2
      ⟨2553, 2561, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_151 :
    m9aba_06ba_odBoxOk 2
      ⟨2561, 2569, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_152 :
    m9aba_06ba_odBoxOk 2
      ⟨2569, 2577, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_153 :
    m9aba_06ba_odBoxOk 2
      ⟨2577, 2585, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_154 :
    m9aba_06ba_odBoxOk 2
      ⟨2585, 2593, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_155 :
    m9aba_06ba_odBoxOk 2
      ⟨2593, 2601, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_156 :
    m9aba_06ba_odBoxOk 2
      ⟨2601, 2609, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_157 :
    m9aba_06ba_odBoxOk 2
      ⟨2609, 2617, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_158 :
    m9aba_06ba_odBoxOk 2
      ⟨2617, 2625, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_159 :
    m9aba_06ba_odBoxOk 2
      ⟨2625, 2633, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_160 :
    m9aba_06ba_odBoxOk 2
      ⟨2633, 2641, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_161 :
    m9aba_06ba_odBoxOk 2
      ⟨2641, 2649, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_162 :
    m9aba_06ba_odBoxOk 2
      ⟨2649, 2657, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_163 :
    m9aba_06ba_odBoxOk 2
      ⟨2657, 2665, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_164 :
    m9aba_06ba_odBoxOk 2
      ⟨2665, 2673, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_165 :
    m9aba_06ba_odBoxOk 2
      ⟨2673, 2681, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_166 :
    m9aba_06ba_odBoxOk 2
      ⟨2681, 2689, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_167 :
    m9aba_06ba_odBoxOk 2
      ⟨2689, 2697, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_168 :
    m9aba_06ba_odBoxOk 2
      ⟨2697, 2705, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_169 :
    m9aba_06ba_odBoxOk 2
      ⟨2705, 2713, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_170 :
    m9aba_06ba_odBoxOk 2
      ⟨2713, 2721, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_171 :
    m9aba_06ba_odBoxOk 2
      ⟨2721, 2737, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_172 :
    m9aba_06ba_odBoxOk 2
      ⟨2737, 2753, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_173 :
    m9aba_06ba_odBoxOk 2
      ⟨2753, 2769, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_174 :
    m9aba_06ba_odBoxOk 2
      ⟨2769, 2785, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_175 :
    m9aba_06ba_odBoxOk 2
      ⟨2785, 2801, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_176 :
    m9aba_06ba_odBoxOk 2
      ⟨2801, 2817, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_177 :
    m9aba_06ba_odBoxOk 2
      ⟨2817, 2833, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_178 :
    m9aba_06ba_odBoxOk 2
      ⟨2833, 2849, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_179 :
    m9aba_06ba_odBoxOk 2
      ⟨2849, 2865, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_180 :
    m9aba_06ba_odBoxOk 2
      ⟨2865, 2881, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_181 :
    m9aba_06ba_odBoxOk 2
      ⟨2881, 2897, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_182 :
    m9aba_06ba_odBoxOk 2
      ⟨2897, 2913, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_183 :
    m9aba_06ba_odBoxOk 2
      ⟨2913, 2929, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_184 :
    m9aba_06ba_odBoxOk 2
      ⟨2929, 2945, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_185 :
    m9aba_06ba_odBoxOk 2
      ⟨2945, 2961, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_186 :
    m9aba_06ba_odBoxOk 2
      ⟨2961, 2977, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_187 :
    m9aba_06ba_odBoxOk 2
      ⟨2977, 2993, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_188 :
    m9aba_06ba_odBoxOk 2
      ⟨2993, 3009, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_189 :
    m9aba_06ba_odBoxOk 2
      ⟨3009, 3025, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_190 :
    m9aba_06ba_odBoxOk 2
      ⟨3025, 3041, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_191 :
    m9aba_06ba_odBoxOk 2
      ⟨3041, 3057, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_192 :
    m9aba_06ba_odBoxOk 2
      ⟨3057, 3073, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_193 :
    m9aba_06ba_odBoxOk 2
      ⟨3073, 3089, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_194 :
    m9aba_06ba_odBoxOk 2
      ⟨3089, 3105, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_195 :
    m9aba_06ba_odBoxOk 2
      ⟨3105, 3121, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_196 :
    m9aba_06ba_odBoxOk 2
      ⟨3121, 3137, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_197 :
    m9aba_06ba_odBoxOk 2
      ⟨3137, 3153, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_198 :
    m9aba_06ba_odBoxOk 2
      ⟨3153, 3169, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_199 :
    m9aba_06ba_odBoxOk 2
      ⟨3169, 3185, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_200 :
    m9aba_06ba_odBoxOk 2
      ⟨3185, 3201, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_201 :
    m9aba_06ba_odBoxOk 2
      ⟨3201, 3217, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_202 :
    m9aba_06ba_odBoxOk 2
      ⟨3217, 3233, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_203 :
    m9aba_06ba_odBoxOk 2
      ⟨3233, 3249, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_204 :
    m9aba_06ba_odBoxOk 2
      ⟨3249, 3265, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_205 :
    m9aba_06ba_odBoxOk 2
      ⟨3265, 3281, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_206 :
    m9aba_06ba_odBoxOk 2
      ⟨3281, 3297, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_207 :
    m9aba_06ba_odBoxOk 2
      ⟨3297, 3313, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_208 :
    m9aba_06ba_odBoxOk 2
      ⟨3313, 3329, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_209 :
    m9aba_06ba_odBoxOk 2
      ⟨3329, 3345, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_210 :
    m9aba_06ba_odBoxOk 2
      ⟨3345, 3361, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_211 :
    m9aba_06ba_odBoxOk 2
      ⟨3361, 3377, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_212 :
    m9aba_06ba_odBoxOk 2
      ⟨3377, 3393, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_213 :
    m9aba_06ba_odBoxOk 2
      ⟨3393, 3409, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_214 :
    m9aba_06ba_odBoxOk 2
      ⟨3409, 3425, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_215 :
    m9aba_06ba_odBoxOk 2
      ⟨3425, 3441, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_216 :
    m9aba_06ba_odBoxOk 2
      ⟨3441, 3457, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_217 :
    m9aba_06ba_odBoxOk 2
      ⟨3457, 3473, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_218 :
    m9aba_06ba_odBoxOk 2
      ⟨3473, 3489, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_219 :
    m9aba_06ba_odBoxOk 2
      ⟨3489, 3505, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_220 :
    m9aba_06ba_odBoxOk 2
      ⟨3505, 3521, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_221 :
    m9aba_06ba_odBoxOk 2
      ⟨3521, 3537, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_222 :
    m9aba_06ba_odBoxOk 2
      ⟨3537, 3553, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_223 :
    m9aba_06ba_odBoxOk 2
      ⟨3553, 3569, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_224 :
    m9aba_06ba_odBoxOk 2
      ⟨3569, 3585, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_225 :
    m9aba_06ba_odBoxOk 2
      ⟨3585, 3601, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_226 :
    m9aba_06ba_odBoxOk 2
      ⟨3601, 3617, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_227 :
    m9aba_06ba_odBoxOk 2
      ⟨3617, 3633, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_228 :
    m9aba_06ba_odBoxOk 2
      ⟨3633, 3649, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_229 :
    m9aba_06ba_odBoxOk 2
      ⟨3649, 3665, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_230 :
    m9aba_06ba_odBoxOk 2
      ⟨3665, 3681, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_231 :
    m9aba_06ba_odBoxOk 2
      ⟨3681, 3697, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_232 :
    m9aba_06ba_odBoxOk 2
      ⟨3697, 3713, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_233 :
    m9aba_06ba_odBoxOk 2
      ⟨3713, 3729, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_234 :
    m9aba_06ba_odBoxOk 2
      ⟨3729, 3745, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_235 :
    m9aba_06ba_odBoxOk 2
      ⟨3745, 3761, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_236 :
    m9aba_06ba_odBoxOk 2
      ⟨3761, 3777, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_237 :
    m9aba_06ba_odBoxOk 2
      ⟨3777, 3793, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_238 :
    m9aba_06ba_odBoxOk 2
      ⟨3793, 3809, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_239 :
    m9aba_06ba_odBoxOk 2
      ⟨3809, 3841, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_240 :
    m9aba_06ba_odBoxOk 2
      ⟨3841, 3873, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_241 :
    m9aba_06ba_odBoxOk 2
      ⟨3873, 3905, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_242 :
    m9aba_06ba_odBoxOk 2
      ⟨3905, 3937, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_243 :
    m9aba_06ba_odBoxOk 2
      ⟨3937, 3969, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_244 :
    m9aba_06ba_odBoxOk 2
      ⟨3969, 4001, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_245 :
    m9aba_06ba_odBoxOk 2
      ⟨4001, 4033, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_246 :
    m9aba_06ba_odBoxOk 2
      ⟨4033, 4065, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_247 :
    m9aba_06ba_odBoxOk 2
      ⟨4065, 4097, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_248 :
    m9aba_06ba_odBoxOk 2
      ⟨4097, 4129, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_249 :
    m9aba_06ba_odBoxOk 2
      ⟨4129, 4161, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_250 :
    m9aba_06ba_odBoxOk 2
      ⟨4161, 4193, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_251 :
    m9aba_06ba_odBoxOk 2
      ⟨4193, 4225, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_252 :
    m9aba_06ba_odBoxOk 2
      ⟨4225, 4257, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_253 :
    m9aba_06ba_odBoxOk 2
      ⟨4257, 4289, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_254 :
    m9aba_06ba_odBoxOk 2
      ⟨4289, 4321, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_255 :
    m9aba_06ba_odBoxOk 2
      ⟨4321, 4353, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_256 :
    m9aba_06ba_odBoxOk 2
      ⟨4353, 4385, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_257 :
    m9aba_06ba_odBoxOk 2
      ⟨4385, 4449, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_258 :
    m9aba_06ba_odBoxOk 2
      ⟨4449, 4513, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_259 :
    m9aba_06ba_odBoxOk 2
      ⟨4513, 4577, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_260 :
    m9aba_06ba_odBoxOk 2
      ⟨4577, 4641, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_261 :
    m9aba_06ba_odBoxOk 2
      ⟨4641, 4705, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_262 :
    m9aba_06ba_odBoxOk 2
      ⟨4705, 4769, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_263 :
    m9aba_06ba_odBoxOk 2
      ⟨4769, 4833, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_264 :
    m9aba_06ba_odBoxOk 2
      ⟨4833, 4897, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_265 :
    m9aba_06ba_odBoxOk 2
      ⟨4897, 4961, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_266 :
    m9aba_06ba_odBoxOk 2
      ⟨4961, 5025, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_267 :
    m9aba_06ba_odBoxOk 2
      ⟨5025, 5089, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_268 :
    m9aba_06ba_odBoxOk 2
      ⟨5089, 5153, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_269 :
    m9aba_06ba_odBoxOk 2
      ⟨5153, 5217, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_270 :
    m9aba_06ba_odBoxOk 2
      ⟨5217, 5281, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_271 :
    m9aba_06ba_odBoxOk 2
      ⟨5281, 5345, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_272 :
    m9aba_06ba_odBoxOk 2
      ⟨5345, 5409, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_273 :
    m9aba_06ba_odBoxOk 2
      ⟨5409, 5473, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_274 :
    m9aba_06ba_odBoxOk 2
      ⟨5473, 5537, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_275 :
    m9aba_06ba_odBoxOk 2
      ⟨5537, 5665, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_276 :
    m9aba_06ba_odBoxOk 2
      ⟨5665, 5793, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_277 :
    m9aba_06ba_odBoxOk 2
      ⟨5793, 5921, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_278 :
    m9aba_06ba_odBoxOk 2
      ⟨5921, 6049, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_279 :
    m9aba_06ba_odBoxOk 2
      ⟨6049, 6177, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_280 :
    m9aba_06ba_odBoxOk 2
      ⟨6177, 6305, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_281 :
    m9aba_06ba_odBoxOk 2
      ⟨6305, 6433, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_282 :
    m9aba_06ba_odBoxOk 2
      ⟨6433, 6561, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_283 :
    m9aba_06ba_odBoxOk 2
      ⟨6561, 6689, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_284 :
    m9aba_06ba_odBoxOk 2
      ⟨6689, 6817, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_285 :
    m9aba_06ba_odBoxOk 2
      ⟨6817, 6945, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_286 :
    m9aba_06ba_odBoxOk 2
      ⟨6945, 7073, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_287 :
    m9aba_06ba_odBoxOk 2
      ⟨7073, 7201, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_288 :
    m9aba_06ba_odBoxOk 2
      ⟨7201, 7329, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_289 :
    m9aba_06ba_odBoxOk 2
      ⟨7329, 7457, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_290 :
    m9aba_06ba_odBoxOk 2
      ⟨7457, 7585, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_291 :
    m9aba_06ba_odBoxOk 2
      ⟨7585, 7713, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_292 :
    m9aba_06ba_odBoxOk 2
      ⟨7713, 7841, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_293 :
    m9aba_06ba_odBoxOk 2
      ⟨7841, 8097, 512, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_294 :
    m9aba_06ba_odBoxOk 2
      ⟨8097, 8353, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_295 :
    m9aba_06ba_odBoxOk 2
      ⟨8353, 8609, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_296 :
    m9aba_06ba_odBoxOk 2
      ⟨8609, 8865, 512, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_297 :
    m9aba_06ba_odBoxOk 2
      ⟨8865, 9121, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_298 :
    m9aba_06ba_odBoxOk 2
      ⟨9121, 9377, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_299 :
    m9aba_06ba_odBoxOk 2
      ⟨9377, 9633, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_300 :
    m9aba_06ba_odBoxOk 2
      ⟨9633, 9889, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_301 :
    m9aba_06ba_odBoxOk 2
      ⟨9889, 10145, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_302 :
    m9aba_06ba_odBoxOk 2
      ⟨10145, 10401, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_303 :
    m9aba_06ba_odBoxOk 2
      ⟨10401, 10657, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_304 :
    m9aba_06ba_odBoxOk 2
      ⟨10657, 10913, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_305 :
    m9aba_06ba_odBoxOk 2
      ⟨10913, 11169, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_306 :
    m9aba_06ba_odBoxOk 2
      ⟨11169, 11425, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_307 :
    m9aba_06ba_odBoxOk 2
      ⟨11425, 11681, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_308 :
    m9aba_06ba_odBoxOk 2
      ⟨11681, 11937, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_309 :
    m9aba_06ba_odBoxOk 2
      ⟨11937, 12193, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_310 :
    m9aba_06ba_odBoxOk 2
      ⟨12193, 12449, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_311 :
    m9aba_06ba_odBoxOk 2
      ⟨12449, 12961, 512, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_312 :
    m9aba_06ba_odBoxOk 2
      ⟨12961, 13473, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_313 :
    m9aba_06ba_odBoxOk 2
      ⟨13473, 13985, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_314 :
    m9aba_06ba_odBoxOk 2
      ⟨13985, 14497, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_315 :
    m9aba_06ba_odBoxOk 2
      ⟨14497, 15009, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_316 :
    m9aba_06ba_odBoxOk 2
      ⟨15009, 15521, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_317 :
    m9aba_06ba_odBoxOk 2
      ⟨15521, 16033, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_318 :
    m9aba_06ba_odBoxOk 2
      ⟨16033, 16545, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_319 :
    m9aba_06ba_odBoxOk 2
      ⟨16545, 17057, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_320 :
    m9aba_06ba_odBoxOk 2
      ⟨17057, 17569, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_321 :
    m9aba_06ba_odBoxOk 2
      ⟨17569, 18081, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_322 :
    m9aba_06ba_odBoxOk 2
      ⟨18081, 18593, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_323 :
    m9aba_06ba_odBoxOk 2
      ⟨18593, 19105, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_324 :
    m9aba_06ba_odBoxOk 2
      ⟨19105, 19617, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_325 :
    m9aba_06ba_odBoxOk 2
      ⟨19617, 20129, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_326 :
    m9aba_06ba_odBoxOk 2
      ⟨20129, 20641, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_327 :
    m9aba_06ba_odBoxOk 2
      ⟨20641, 21153, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_328 :
    m9aba_06ba_odBoxOk 2
      ⟨21153, 22177, 512, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_329 :
    m9aba_06ba_odBoxOk 2
      ⟨22177, 23201, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_330 :
    m9aba_06ba_odBoxOk 2
      ⟨46402, 47777, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_331 :
    m9aba_06ba_odBoxOk 2
      ⟨47777, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 2
      48 1
      2034 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 2
      48 1
      3 1 (m9aba_06ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_59 <|
  hr
private theorem m9aba_06ba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 2
      48 1
      2313 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 2
      48 1
      2034 512 (m9aba_06ba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_119 <|
  hr
private theorem m9aba_06ba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 2
      48 1
      2865 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 2
      48 1
      2313 512 (m9aba_06ba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_179 <|
  hr
private theorem m9aba_06ba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 2
      48 1
      3841 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 2
      48 1
      2865 512 (m9aba_06ba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_239 <|
  hr
private theorem m9aba_06ba_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 2
      48 1
      9633 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 2
      48 1
      3841 512 (m9aba_06ba_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_299 <|
  hr
private theorem m9aba_06ba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 2
      48 1
      9633 512 m9aba_06ba_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06ba_od2_331 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba_06ba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06ba_pPos m9aba_06ba_pNeg m9aba_06ba_pPosCol m9aba_06ba_pNegCol
      16528 16544 44020 44045 32000 2
      48 1
      3 1 m9aba_06ba_od2_boxes = true :=
  m9aba_06ba_od2_ok_s0 <|
  m9aba_06ba_od2_ok_s1 <|
  m9aba_06ba_od2_ok_s2 <|
  m9aba_06ba_od2_ok_s3 <|
  m9aba_06ba_od2_ok_s4 <|
  m9aba_06ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
