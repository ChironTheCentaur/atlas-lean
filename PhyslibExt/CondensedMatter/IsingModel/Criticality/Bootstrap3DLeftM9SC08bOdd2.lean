/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC08bCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.517]x[1.378,1.3785]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9sc_08b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_08b_od2_0 :
    m9sc_08b_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_1 :
    m9sc_08b_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_2 :
    m9sc_08b_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_3 :
    m9sc_08b_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_4 :
    m9sc_08b_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_5 :
    m9sc_08b_odBoxOk 2
      ⟨54, 55, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_6 :
    m9sc_08b_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_7 :
    m9sc_08b_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_8 :
    m9sc_08b_odBoxOk 2
      ⟨225, 226, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_9 :
    m9sc_08b_odBoxOk 2
      ⟨226, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_10 :
    m9sc_08b_odBoxOk 2
      ⟨227, 228, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_11 :
    m9sc_08b_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_12 :
    m9sc_08b_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_13 :
    m9sc_08b_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_14 :
    m9sc_08b_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_15 :
    m9sc_08b_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_16 :
    m9sc_08b_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_17 :
    m9sc_08b_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_18 :
    m9sc_08b_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_19 :
    m9sc_08b_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_20 :
    m9sc_08b_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_21 :
    m9sc_08b_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_22 :
    m9sc_08b_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_23 :
    m9sc_08b_odBoxOk 2
      ⟨240, 241, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_24 :
    m9sc_08b_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_25 :
    m9sc_08b_odBoxOk 2
      ⟨242, 243, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_26 :
    m9sc_08b_odBoxOk 2
      ⟨486, 487, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_27 :
    m9sc_08b_odBoxOk 2
      ⟨487, 488, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_28 :
    m9sc_08b_odBoxOk 2
      ⟨488, 489, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_29 :
    m9sc_08b_odBoxOk 2
      ⟨489, 490, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_30 :
    m9sc_08b_odBoxOk 2
      ⟨490, 491, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_31 :
    m9sc_08b_odBoxOk 2
      ⟨491, 492, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_32 :
    m9sc_08b_odBoxOk 2
      ⟨492, 493, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_33 :
    m9sc_08b_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_34 :
    m9sc_08b_odBoxOk 2
      ⟨494, 495, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_35 :
    m9sc_08b_odBoxOk 2
      ⟨495, 496, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_36 :
    m9sc_08b_odBoxOk 2
      ⟨496, 497, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_37 :
    m9sc_08b_odBoxOk 2
      ⟨497, 498, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_38 :
    m9sc_08b_odBoxOk 2
      ⟨498, 499, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_39 :
    m9sc_08b_odBoxOk 2
      ⟨998, 999, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_40 :
    m9sc_08b_odBoxOk 2
      ⟨999, 1000, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_41 :
    m9sc_08b_odBoxOk 2
      ⟨1000, 1001, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_42 :
    m9sc_08b_odBoxOk 2
      ⟨1001, 1002, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_43 :
    m9sc_08b_odBoxOk 2
      ⟨1002, 1003, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_44 :
    m9sc_08b_odBoxOk 2
      ⟨1003, 1004, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_45 :
    m9sc_08b_odBoxOk 2
      ⟨1004, 1005, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_46 :
    m9sc_08b_odBoxOk 2
      ⟨1005, 1006, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_47 :
    m9sc_08b_odBoxOk 2
      ⟨1006, 1007, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_48 :
    m9sc_08b_odBoxOk 2
      ⟨1007, 1008, 256, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_49 :
    m9sc_08b_odBoxOk 2
      ⟨2016, 2017, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_50 :
    m9sc_08b_odBoxOk 2
      ⟨2017, 2018, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_51 :
    m9sc_08b_odBoxOk 2
      ⟨2018, 2019, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_52 :
    m9sc_08b_odBoxOk 2
      ⟨2019, 2020, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_53 :
    m9sc_08b_odBoxOk 2
      ⟨2020, 2021, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_54 :
    m9sc_08b_odBoxOk 2
      ⟨2021, 2022, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_55 :
    m9sc_08b_odBoxOk 2
      ⟨2022, 2023, 512, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_56 :
    m9sc_08b_odBoxOk 2
      ⟨2023, 2024, 512, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_57 :
    m9sc_08b_odBoxOk 2
      ⟨2024, 2025, 512, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_58 :
    m9sc_08b_odBoxOk 2
      ⟨2025, 2026, 512, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_59 :
    m9sc_08b_odBoxOk 2
      ⟨2026, 2027, 512, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_60 :
    m9sc_08b_odBoxOk 2
      ⟨2027, 2028, 512, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_61 :
    m9sc_08b_odBoxOk 2
      ⟨2028, 2029, 512, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_62 :
    m9sc_08b_odBoxOk 2
      ⟨2029, 2030, 512, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_63 :
    m9sc_08b_odBoxOk 2
      ⟨2030, 2031, 512, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_64 :
    m9sc_08b_odBoxOk 2
      ⟨2031, 2032, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_65 :
    m9sc_08b_odBoxOk 2
      ⟨2032, 2033, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_66 :
    m9sc_08b_odBoxOk 2
      ⟨2033, 2034, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_67 :
    m9sc_08b_odBoxOk 2
      ⟨2034, 2035, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_68 :
    m9sc_08b_odBoxOk 2
      ⟨2035, 2036, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_69 :
    m9sc_08b_odBoxOk 2
      ⟨2036, 2037, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_70 :
    m9sc_08b_odBoxOk 2
      ⟨2037, 2038, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_71 :
    m9sc_08b_odBoxOk 2
      ⟨2038, 2039, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_72 :
    m9sc_08b_odBoxOk 2
      ⟨2039, 2041, 512, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_73 :
    m9sc_08b_odBoxOk 2
      ⟨2041, 2043, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_74 :
    m9sc_08b_odBoxOk 2
      ⟨2043, 2045, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_75 :
    m9sc_08b_odBoxOk 2
      ⟨2045, 2047, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_76 :
    m9sc_08b_odBoxOk 2
      ⟨2047, 2049, 512, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_77 :
    m9sc_08b_odBoxOk 2
      ⟨2049, 2051, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_78 :
    m9sc_08b_odBoxOk 2
      ⟨2051, 2053, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_79 :
    m9sc_08b_odBoxOk 2
      ⟨2053, 2055, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_80 :
    m9sc_08b_odBoxOk 2
      ⟨2055, 2057, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_81 :
    m9sc_08b_odBoxOk 2
      ⟨2057, 2059, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_82 :
    m9sc_08b_odBoxOk 2
      ⟨2059, 2061, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_83 :
    m9sc_08b_odBoxOk 2
      ⟨2061, 2063, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_84 :
    m9sc_08b_odBoxOk 2
      ⟨2063, 2065, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_85 :
    m9sc_08b_odBoxOk 2
      ⟨2065, 2067, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_86 :
    m9sc_08b_odBoxOk 2
      ⟨2067, 2071, 512, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_87 :
    m9sc_08b_odBoxOk 2
      ⟨2071, 2075, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_88 :
    m9sc_08b_odBoxOk 2
      ⟨2075, 2079, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_89 :
    m9sc_08b_odBoxOk 2
      ⟨2079, 2083, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_90 :
    m9sc_08b_odBoxOk 2
      ⟨2083, 2087, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_91 :
    m9sc_08b_odBoxOk 2
      ⟨2087, 2091, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_92 :
    m9sc_08b_odBoxOk 2
      ⟨2091, 2095, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_93 :
    m9sc_08b_odBoxOk 2
      ⟨2095, 2099, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_94 :
    m9sc_08b_odBoxOk 2
      ⟨2099, 2103, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_95 :
    m9sc_08b_odBoxOk 2
      ⟨2103, 2107, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_96 :
    m9sc_08b_odBoxOk 2
      ⟨2107, 2111, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_97 :
    m9sc_08b_odBoxOk 2
      ⟨2111, 2115, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_98 :
    m9sc_08b_odBoxOk 2
      ⟨2115, 2119, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_99 :
    m9sc_08b_odBoxOk 2
      ⟨2119, 2123, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_100 :
    m9sc_08b_odBoxOk 2
      ⟨2123, 2127, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_101 :
    m9sc_08b_odBoxOk 2
      ⟨2127, 2131, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_102 :
    m9sc_08b_odBoxOk 2
      ⟨2131, 2135, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_103 :
    m9sc_08b_odBoxOk 2
      ⟨2135, 2139, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_104 :
    m9sc_08b_odBoxOk 2
      ⟨2139, 2143, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_105 :
    m9sc_08b_odBoxOk 2
      ⟨2143, 2147, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_106 :
    m9sc_08b_odBoxOk 2
      ⟨2147, 2151, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_107 :
    m9sc_08b_odBoxOk 2
      ⟨2151, 2155, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_108 :
    m9sc_08b_odBoxOk 2
      ⟨2155, 2159, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_109 :
    m9sc_08b_odBoxOk 2
      ⟨2159, 2163, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_110 :
    m9sc_08b_odBoxOk 2
      ⟨2163, 2167, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_111 :
    m9sc_08b_odBoxOk 2
      ⟨2167, 2171, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_112 :
    m9sc_08b_odBoxOk 2
      ⟨2171, 2175, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_113 :
    m9sc_08b_odBoxOk 2
      ⟨2175, 2179, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_114 :
    m9sc_08b_odBoxOk 2
      ⟨2179, 2183, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_115 :
    m9sc_08b_odBoxOk 2
      ⟨2183, 2187, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_116 :
    m9sc_08b_odBoxOk 2
      ⟨2187, 2191, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_117 :
    m9sc_08b_odBoxOk 2
      ⟨2191, 2195, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_118 :
    m9sc_08b_odBoxOk 2
      ⟨2195, 2199, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_119 :
    m9sc_08b_odBoxOk 2
      ⟨2199, 2203, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_120 :
    m9sc_08b_odBoxOk 2
      ⟨2203, 2207, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_121 :
    m9sc_08b_odBoxOk 2
      ⟨2207, 2211, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_122 :
    m9sc_08b_odBoxOk 2
      ⟨2211, 2215, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_123 :
    m9sc_08b_odBoxOk 2
      ⟨2215, 2219, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_124 :
    m9sc_08b_odBoxOk 2
      ⟨2219, 2223, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_125 :
    m9sc_08b_odBoxOk 2
      ⟨2223, 2227, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_126 :
    m9sc_08b_odBoxOk 2
      ⟨2227, 2231, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_127 :
    m9sc_08b_odBoxOk 2
      ⟨2231, 2235, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_128 :
    m9sc_08b_odBoxOk 2
      ⟨2235, 2239, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_129 :
    m9sc_08b_odBoxOk 2
      ⟨2239, 2243, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_130 :
    m9sc_08b_odBoxOk 2
      ⟨2243, 2247, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_131 :
    m9sc_08b_odBoxOk 2
      ⟨2247, 2251, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_132 :
    m9sc_08b_odBoxOk 2
      ⟨2251, 2255, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_133 :
    m9sc_08b_odBoxOk 2
      ⟨2255, 2259, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_134 :
    m9sc_08b_odBoxOk 2
      ⟨2259, 2263, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_135 :
    m9sc_08b_odBoxOk 2
      ⟨2263, 2267, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_136 :
    m9sc_08b_odBoxOk 2
      ⟨2267, 2271, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_137 :
    m9sc_08b_odBoxOk 2
      ⟨2271, 2275, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_138 :
    m9sc_08b_odBoxOk 2
      ⟨2275, 2279, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_139 :
    m9sc_08b_odBoxOk 2
      ⟨2279, 2283, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_140 :
    m9sc_08b_odBoxOk 2
      ⟨2283, 2287, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_141 :
    m9sc_08b_odBoxOk 2
      ⟨2287, 2291, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_142 :
    m9sc_08b_odBoxOk 2
      ⟨2291, 2295, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_143 :
    m9sc_08b_odBoxOk 2
      ⟨2295, 2299, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_144 :
    m9sc_08b_odBoxOk 2
      ⟨2299, 2303, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_145 :
    m9sc_08b_odBoxOk 2
      ⟨2303, 2307, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_146 :
    m9sc_08b_odBoxOk 2
      ⟨2307, 2311, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_147 :
    m9sc_08b_odBoxOk 2
      ⟨2311, 2315, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_148 :
    m9sc_08b_odBoxOk 2
      ⟨2315, 2319, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_149 :
    m9sc_08b_odBoxOk 2
      ⟨2319, 2323, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_150 :
    m9sc_08b_odBoxOk 2
      ⟨2323, 2327, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_151 :
    m9sc_08b_odBoxOk 2
      ⟨2327, 2331, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_152 :
    m9sc_08b_odBoxOk 2
      ⟨2331, 2335, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_153 :
    m9sc_08b_odBoxOk 2
      ⟨2335, 2339, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_154 :
    m9sc_08b_odBoxOk 2
      ⟨2339, 2343, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_155 :
    m9sc_08b_odBoxOk 2
      ⟨2343, 2347, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_156 :
    m9sc_08b_odBoxOk 2
      ⟨2347, 2351, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_157 :
    m9sc_08b_odBoxOk 2
      ⟨2351, 2355, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_158 :
    m9sc_08b_odBoxOk 2
      ⟨2355, 2359, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_159 :
    m9sc_08b_odBoxOk 2
      ⟨2359, 2363, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_160 :
    m9sc_08b_odBoxOk 2
      ⟨2363, 2367, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_161 :
    m9sc_08b_odBoxOk 2
      ⟨2367, 2371, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_162 :
    m9sc_08b_odBoxOk 2
      ⟨2371, 2375, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_163 :
    m9sc_08b_odBoxOk 2
      ⟨2375, 2379, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_164 :
    m9sc_08b_odBoxOk 2
      ⟨2379, 2383, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_165 :
    m9sc_08b_odBoxOk 2
      ⟨2383, 2387, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_166 :
    m9sc_08b_odBoxOk 2
      ⟨2387, 2391, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_167 :
    m9sc_08b_odBoxOk 2
      ⟨2391, 2395, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_168 :
    m9sc_08b_odBoxOk 2
      ⟨2395, 2399, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_169 :
    m9sc_08b_odBoxOk 2
      ⟨2399, 2403, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_170 :
    m9sc_08b_odBoxOk 2
      ⟨2403, 2407, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_171 :
    m9sc_08b_odBoxOk 2
      ⟨2407, 2411, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_172 :
    m9sc_08b_odBoxOk 2
      ⟨2411, 2415, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_173 :
    m9sc_08b_odBoxOk 2
      ⟨2415, 2419, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_174 :
    m9sc_08b_odBoxOk 2
      ⟨2419, 2423, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_175 :
    m9sc_08b_odBoxOk 2
      ⟨2423, 2427, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_176 :
    m9sc_08b_odBoxOk 2
      ⟨2427, 2431, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_177 :
    m9sc_08b_odBoxOk 2
      ⟨2431, 2435, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_178 :
    m9sc_08b_odBoxOk 2
      ⟨2435, 2443, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_179 :
    m9sc_08b_odBoxOk 2
      ⟨2443, 2451, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_180 :
    m9sc_08b_odBoxOk 2
      ⟨2451, 2459, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_181 :
    m9sc_08b_odBoxOk 2
      ⟨2459, 2467, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_182 :
    m9sc_08b_odBoxOk 2
      ⟨2467, 2475, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_183 :
    m9sc_08b_odBoxOk 2
      ⟨2475, 2483, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_184 :
    m9sc_08b_odBoxOk 2
      ⟨2483, 2491, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_185 :
    m9sc_08b_odBoxOk 2
      ⟨2491, 2499, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_186 :
    m9sc_08b_odBoxOk 2
      ⟨2499, 2507, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_187 :
    m9sc_08b_odBoxOk 2
      ⟨2507, 2515, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_188 :
    m9sc_08b_odBoxOk 2
      ⟨2515, 2523, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_189 :
    m9sc_08b_odBoxOk 2
      ⟨2523, 2531, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_190 :
    m9sc_08b_odBoxOk 2
      ⟨2531, 2539, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_191 :
    m9sc_08b_odBoxOk 2
      ⟨2539, 2547, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_192 :
    m9sc_08b_odBoxOk 2
      ⟨2547, 2555, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_193 :
    m9sc_08b_odBoxOk 2
      ⟨2555, 2563, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_194 :
    m9sc_08b_odBoxOk 2
      ⟨2563, 2571, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_195 :
    m9sc_08b_odBoxOk 2
      ⟨2571, 2579, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_196 :
    m9sc_08b_odBoxOk 2
      ⟨2579, 2587, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_197 :
    m9sc_08b_odBoxOk 2
      ⟨2587, 2595, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_198 :
    m9sc_08b_odBoxOk 2
      ⟨2595, 2603, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_199 :
    m9sc_08b_odBoxOk 2
      ⟨2603, 2611, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_200 :
    m9sc_08b_odBoxOk 2
      ⟨2611, 2619, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_201 :
    m9sc_08b_odBoxOk 2
      ⟨2619, 2627, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_202 :
    m9sc_08b_odBoxOk 2
      ⟨2627, 2635, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_203 :
    m9sc_08b_odBoxOk 2
      ⟨2635, 2643, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_204 :
    m9sc_08b_odBoxOk 2
      ⟨2643, 2651, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_205 :
    m9sc_08b_odBoxOk 2
      ⟨2651, 2659, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_206 :
    m9sc_08b_odBoxOk 2
      ⟨2659, 2667, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_207 :
    m9sc_08b_odBoxOk 2
      ⟨2667, 2675, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_208 :
    m9sc_08b_odBoxOk 2
      ⟨2675, 2683, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_209 :
    m9sc_08b_odBoxOk 2
      ⟨2683, 2691, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_210 :
    m9sc_08b_odBoxOk 2
      ⟨2691, 2699, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_211 :
    m9sc_08b_odBoxOk 2
      ⟨2699, 2707, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_212 :
    m9sc_08b_odBoxOk 2
      ⟨2707, 2715, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_213 :
    m9sc_08b_odBoxOk 2
      ⟨2715, 2731, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_214 :
    m9sc_08b_odBoxOk 2
      ⟨2731, 2747, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_215 :
    m9sc_08b_odBoxOk 2
      ⟨2747, 2763, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_216 :
    m9sc_08b_odBoxOk 2
      ⟨2763, 2779, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_217 :
    m9sc_08b_odBoxOk 2
      ⟨2779, 2795, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_218 :
    m9sc_08b_odBoxOk 2
      ⟨2795, 2811, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_219 :
    m9sc_08b_odBoxOk 2
      ⟨2811, 2827, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_220 :
    m9sc_08b_odBoxOk 2
      ⟨2827, 2843, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_221 :
    m9sc_08b_odBoxOk 2
      ⟨2843, 2859, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_222 :
    m9sc_08b_odBoxOk 2
      ⟨2859, 2875, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_223 :
    m9sc_08b_odBoxOk 2
      ⟨2875, 2891, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_224 :
    m9sc_08b_odBoxOk 2
      ⟨2891, 2907, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_225 :
    m9sc_08b_odBoxOk 2
      ⟨2907, 2923, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_226 :
    m9sc_08b_odBoxOk 2
      ⟨2923, 2939, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_227 :
    m9sc_08b_odBoxOk 2
      ⟨2939, 2955, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_228 :
    m9sc_08b_odBoxOk 2
      ⟨2955, 2971, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_229 :
    m9sc_08b_odBoxOk 2
      ⟨2971, 2987, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_230 :
    m9sc_08b_odBoxOk 2
      ⟨2987, 3003, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_231 :
    m9sc_08b_odBoxOk 2
      ⟨3003, 3019, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_232 :
    m9sc_08b_odBoxOk 2
      ⟨3019, 3035, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_233 :
    m9sc_08b_odBoxOk 2
      ⟨3035, 3051, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_234 :
    m9sc_08b_odBoxOk 2
      ⟨3051, 3067, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_235 :
    m9sc_08b_odBoxOk 2
      ⟨3067, 3083, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_236 :
    m9sc_08b_odBoxOk 2
      ⟨3083, 3099, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_237 :
    m9sc_08b_odBoxOk 2
      ⟨3099, 3115, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_238 :
    m9sc_08b_odBoxOk 2
      ⟨3115, 3131, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_239 :
    m9sc_08b_odBoxOk 2
      ⟨3131, 3147, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_240 :
    m9sc_08b_odBoxOk 2
      ⟨3147, 3163, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_241 :
    m9sc_08b_odBoxOk 2
      ⟨3163, 3179, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_242 :
    m9sc_08b_odBoxOk 2
      ⟨3179, 3195, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_243 :
    m9sc_08b_odBoxOk 2
      ⟨3195, 3211, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_244 :
    m9sc_08b_odBoxOk 2
      ⟨3211, 3227, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_245 :
    m9sc_08b_odBoxOk 2
      ⟨3227, 3243, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_246 :
    m9sc_08b_odBoxOk 2
      ⟨3243, 3259, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_247 :
    m9sc_08b_odBoxOk 2
      ⟨3259, 3275, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_248 :
    m9sc_08b_odBoxOk 2
      ⟨3275, 3291, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_249 :
    m9sc_08b_odBoxOk 2
      ⟨3291, 3307, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_250 :
    m9sc_08b_odBoxOk 2
      ⟨3307, 3323, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_251 :
    m9sc_08b_odBoxOk 2
      ⟨3323, 3331, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_252 :
    m9sc_08b_odBoxOk 2
      ⟨3331, 3339, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_253 :
    m9sc_08b_odBoxOk 2
      ⟨3339, 3347, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_254 :
    m9sc_08b_odBoxOk 2
      ⟨3347, 3355, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_255 :
    m9sc_08b_odBoxOk 2
      ⟨3355, 3363, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_256 :
    m9sc_08b_odBoxOk 2
      ⟨3363, 3371, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_257 :
    m9sc_08b_odBoxOk 2
      ⟨3371, 3379, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_258 :
    m9sc_08b_odBoxOk 2
      ⟨3379, 3387, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_259 :
    m9sc_08b_odBoxOk 2
      ⟨3387, 3395, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_260 :
    m9sc_08b_odBoxOk 2
      ⟨3395, 3403, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_261 :
    m9sc_08b_odBoxOk 2
      ⟨3403, 3411, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_262 :
    m9sc_08b_odBoxOk 2
      ⟨3411, 3419, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_263 :
    m9sc_08b_odBoxOk 2
      ⟨3419, 3427, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_264 :
    m9sc_08b_odBoxOk 2
      ⟨3427, 3443, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_265 :
    m9sc_08b_odBoxOk 2
      ⟨3443, 3459, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_266 :
    m9sc_08b_odBoxOk 2
      ⟨3459, 3475, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_267 :
    m9sc_08b_odBoxOk 2
      ⟨3475, 3491, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_268 :
    m9sc_08b_odBoxOk 2
      ⟨3491, 3507, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_269 :
    m9sc_08b_odBoxOk 2
      ⟨3507, 3523, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_270 :
    m9sc_08b_odBoxOk 2
      ⟨3523, 3539, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_271 :
    m9sc_08b_odBoxOk 2
      ⟨3539, 3555, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_272 :
    m9sc_08b_odBoxOk 2
      ⟨3555, 3571, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_273 :
    m9sc_08b_odBoxOk 2
      ⟨3571, 3587, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_274 :
    m9sc_08b_odBoxOk 2
      ⟨3587, 3603, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_275 :
    m9sc_08b_odBoxOk 2
      ⟨3603, 3619, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_276 :
    m9sc_08b_odBoxOk 2
      ⟨3619, 3635, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_277 :
    m9sc_08b_odBoxOk 2
      ⟨3635, 3651, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_278 :
    m9sc_08b_odBoxOk 2
      ⟨3651, 3667, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_279 :
    m9sc_08b_odBoxOk 2
      ⟨3667, 3683, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_280 :
    m9sc_08b_odBoxOk 2
      ⟨3683, 3699, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_281 :
    m9sc_08b_odBoxOk 2
      ⟨3699, 3715, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_282 :
    m9sc_08b_odBoxOk 2
      ⟨3715, 3731, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_283 :
    m9sc_08b_odBoxOk 2
      ⟨3731, 3747, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_284 :
    m9sc_08b_odBoxOk 2
      ⟨3747, 3763, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_285 :
    m9sc_08b_odBoxOk 2
      ⟨3763, 3779, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_286 :
    m9sc_08b_odBoxOk 2
      ⟨3779, 3795, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_287 :
    m9sc_08b_odBoxOk 2
      ⟨3795, 3827, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_288 :
    m9sc_08b_odBoxOk 2
      ⟨3827, 3859, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_289 :
    m9sc_08b_odBoxOk 2
      ⟨3859, 3891, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_290 :
    m9sc_08b_odBoxOk 2
      ⟨3891, 3923, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_291 :
    m9sc_08b_odBoxOk 2
      ⟨3923, 3955, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_292 :
    m9sc_08b_odBoxOk 2
      ⟨3955, 3987, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_293 :
    m9sc_08b_odBoxOk 2
      ⟨3987, 4019, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_294 :
    m9sc_08b_odBoxOk 2
      ⟨4019, 4051, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_295 :
    m9sc_08b_odBoxOk 2
      ⟨4051, 4083, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_296 :
    m9sc_08b_odBoxOk 2
      ⟨4083, 4115, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_297 :
    m9sc_08b_odBoxOk 2
      ⟨4115, 4147, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_298 :
    m9sc_08b_odBoxOk 2
      ⟨4147, 4179, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_299 :
    m9sc_08b_odBoxOk 2
      ⟨4179, 4211, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_300 :
    m9sc_08b_odBoxOk 2
      ⟨4211, 4243, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_301 :
    m9sc_08b_odBoxOk 2
      ⟨4243, 4275, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_302 :
    m9sc_08b_odBoxOk 2
      ⟨4275, 4307, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_303 :
    m9sc_08b_odBoxOk 2
      ⟨4307, 4339, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_304 :
    m9sc_08b_odBoxOk 2
      ⟨4339, 4403, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_305 :
    m9sc_08b_odBoxOk 2
      ⟨4403, 4467, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_306 :
    m9sc_08b_odBoxOk 2
      ⟨4467, 4531, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_307 :
    m9sc_08b_odBoxOk 2
      ⟨4531, 4595, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_308 :
    m9sc_08b_odBoxOk 2
      ⟨4595, 4659, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_309 :
    m9sc_08b_odBoxOk 2
      ⟨4659, 4723, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_310 :
    m9sc_08b_odBoxOk 2
      ⟨4723, 4787, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_311 :
    m9sc_08b_odBoxOk 2
      ⟨4787, 4851, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_312 :
    m9sc_08b_odBoxOk 2
      ⟨4851, 4915, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_313 :
    m9sc_08b_odBoxOk 2
      ⟨4915, 4979, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_314 :
    m9sc_08b_odBoxOk 2
      ⟨4979, 5043, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_315 :
    m9sc_08b_odBoxOk 2
      ⟨5043, 5107, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_316 :
    m9sc_08b_odBoxOk 2
      ⟨5107, 5171, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_317 :
    m9sc_08b_odBoxOk 2
      ⟨5171, 5235, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_318 :
    m9sc_08b_odBoxOk 2
      ⟨5235, 5299, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_319 :
    m9sc_08b_odBoxOk 2
      ⟨5299, 5363, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_320 :
    m9sc_08b_odBoxOk 2
      ⟨5363, 5491, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_321 :
    m9sc_08b_odBoxOk 2
      ⟨5491, 5619, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_322 :
    m9sc_08b_odBoxOk 2
      ⟨5619, 5747, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_323 :
    m9sc_08b_odBoxOk 2
      ⟨5747, 5875, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_324 :
    m9sc_08b_odBoxOk 2
      ⟨5875, 6003, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_325 :
    m9sc_08b_odBoxOk 2
      ⟨6003, 6131, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_326 :
    m9sc_08b_odBoxOk 2
      ⟨6131, 6259, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_327 :
    m9sc_08b_odBoxOk 2
      ⟨6259, 6387, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_328 :
    m9sc_08b_odBoxOk 2
      ⟨6387, 6515, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_329 :
    m9sc_08b_odBoxOk 2
      ⟨6515, 6643, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_330 :
    m9sc_08b_odBoxOk 2
      ⟨6643, 6771, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_331 :
    m9sc_08b_odBoxOk 2
      ⟨6771, 6899, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_332 :
    m9sc_08b_odBoxOk 2
      ⟨6899, 7027, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_333 :
    m9sc_08b_odBoxOk 2
      ⟨7027, 7155, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_334 :
    m9sc_08b_odBoxOk 2
      ⟨7155, 7283, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_335 :
    m9sc_08b_odBoxOk 2
      ⟨7283, 7411, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_336 :
    m9sc_08b_odBoxOk 2
      ⟨7411, 7667, 512, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_337 :
    m9sc_08b_odBoxOk 2
      ⟨7667, 7923, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_338 :
    m9sc_08b_odBoxOk 2
      ⟨7923, 8179, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_339 :
    m9sc_08b_odBoxOk 2
      ⟨8179, 8435, 512, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_340 :
    m9sc_08b_odBoxOk 2
      ⟨8435, 8691, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_341 :
    m9sc_08b_odBoxOk 2
      ⟨8691, 8947, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_342 :
    m9sc_08b_odBoxOk 2
      ⟨8947, 9203, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_343 :
    m9sc_08b_odBoxOk 2
      ⟨9203, 9459, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_344 :
    m9sc_08b_odBoxOk 2
      ⟨9459, 9715, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_345 :
    m9sc_08b_odBoxOk 2
      ⟨9715, 9971, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_346 :
    m9sc_08b_odBoxOk 2
      ⟨9971, 10227, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_347 :
    m9sc_08b_odBoxOk 2
      ⟨10227, 10483, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_348 :
    m9sc_08b_odBoxOk 2
      ⟨10483, 10739, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_349 :
    m9sc_08b_odBoxOk 2
      ⟨10739, 10995, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_350 :
    m9sc_08b_odBoxOk 2
      ⟨10995, 11251, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_351 :
    m9sc_08b_odBoxOk 2
      ⟨11251, 11763, 512, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_352 :
    m9sc_08b_odBoxOk 2
      ⟨11763, 12275, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_353 :
    m9sc_08b_odBoxOk 2
      ⟨12275, 12787, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_354 :
    m9sc_08b_odBoxOk 2
      ⟨12787, 13299, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_355 :
    m9sc_08b_odBoxOk 2
      ⟨13299, 13811, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_356 :
    m9sc_08b_odBoxOk 2
      ⟨13811, 14323, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_357 :
    m9sc_08b_odBoxOk 2
      ⟨14323, 14835, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_358 :
    m9sc_08b_odBoxOk 2
      ⟨14835, 15347, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_359 :
    m9sc_08b_odBoxOk 2
      ⟨15347, 15859, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_360 :
    m9sc_08b_odBoxOk 2
      ⟨15859, 16371, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_361 :
    m9sc_08b_odBoxOk 2
      ⟨16371, 16883, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_362 :
    m9sc_08b_odBoxOk 2
      ⟨16883, 17395, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_363 :
    m9sc_08b_odBoxOk 2
      ⟨17395, 17907, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_364 :
    m9sc_08b_odBoxOk 2
      ⟨17907, 18419, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_365 :
    m9sc_08b_odBoxOk 2
      ⟨18419, 18931, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_366 :
    m9sc_08b_odBoxOk 2
      ⟨18931, 19955, 512, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_367 :
    m9sc_08b_odBoxOk 2
      ⟨19955, 20979, 512, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_368 :
    m9sc_08b_odBoxOk 2
      ⟨20979, 22003, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_369 :
    m9sc_08b_odBoxOk 2
      ⟨22003, 23027, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_370 :
    m9sc_08b_odBoxOk 2
      ⟨46054, 47603, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_371 :
    m9sc_08b_odBoxOk 2
      ⟨47603, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 2
      48 1
      2027 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 2
      48 1
      3 1 (m9sc_08b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_59 <|
  hr
private theorem m9sc_08b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 2
      48 1
      2203 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 2
      48 1
      2027 512 (m9sc_08b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_119 <|
  hr
private theorem m9sc_08b_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 2
      48 1
      2451 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 2
      48 1
      2203 512 (m9sc_08b_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_179 <|
  hr
private theorem m9sc_08b_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 2
      48 1
      3147 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 2
      48 1
      2451 512 (m9sc_08b_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_239 <|
  hr
private theorem m9sc_08b_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 2
      48 1
      4211 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 2
      48 1
      3147 512 (m9sc_08b_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_299 <|
  hr
private theorem m9sc_08b_od2_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 2
      48 1
      15859 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 2
      48 1
      4211 512 (m9sc_08b_od2_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_359 <|
  hr
private theorem m9sc_08b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 2
      48 1
      15859 512 m9sc_08b_od2_boxes_c6 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od2_371 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_08b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 2
      48 1
      3 1 m9sc_08b_od2_boxes = true :=
  m9sc_08b_od2_ok_s0 <|
  m9sc_08b_od2_ok_s1 <|
  m9sc_08b_od2_ok_s2 <|
  m9sc_08b_od2_ok_s3 <|
  m9sc_08b_od2_ok_s4 <|
  m9sc_08b_od2_ok_s5 <|
  m9sc_08b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
