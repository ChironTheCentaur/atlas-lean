/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B02bCore

/-!
# Mixed Odd Chunk 2 for `[0.518225,0.5184]x[1.39985,1.399915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6r7b_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_02b_od2_0 :
    b6r7b_02b_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 3, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_1 :
    b6r7b_02b_odBoxOk 2
      ⟨25, 26, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_2 :
    b6r7b_02b_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_3 :
    b6r7b_02b_odBoxOk 2
      ⟨53, 54, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_4 :
    b6r7b_02b_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_5 :
    b6r7b_02b_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_6 :
    b6r7b_02b_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_7 :
    b6r7b_02b_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_8 :
    b6r7b_02b_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_9 :
    b6r7b_02b_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_10 :
    b6r7b_02b_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_11 :
    b6r7b_02b_odBoxOk 2
      ⟨117, 118, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_12 :
    b6r7b_02b_odBoxOk 2
      ⟨118, 119, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_13 :
    b6r7b_02b_odBoxOk 2
      ⟨119, 120, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_14 :
    b6r7b_02b_odBoxOk 2
      ⟨120, 121, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_15 :
    b6r7b_02b_odBoxOk 2
      ⟨242, 243, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_16 :
    b6r7b_02b_odBoxOk 2
      ⟨243, 244, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_17 :
    b6r7b_02b_odBoxOk 2
      ⟨244, 245, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_18 :
    b6r7b_02b_odBoxOk 2
      ⟨245, 246, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_19 :
    b6r7b_02b_odBoxOk 2
      ⟨246, 247, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_20 :
    b6r7b_02b_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_21 :
    b6r7b_02b_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_22 :
    b6r7b_02b_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_23 :
    b6r7b_02b_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_24 :
    b6r7b_02b_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_25 :
    b6r7b_02b_odBoxOk 2
      ⟨252, 253, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_26 :
    b6r7b_02b_odBoxOk 2
      ⟨253, 254, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_27 :
    b6r7b_02b_odBoxOk 2
      ⟨508, 509, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_28 :
    b6r7b_02b_odBoxOk 2
      ⟨509, 510, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_29 :
    b6r7b_02b_odBoxOk 2
      ⟨510, 511, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_30 :
    b6r7b_02b_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_31 :
    b6r7b_02b_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_32 :
    b6r7b_02b_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_33 :
    b6r7b_02b_odBoxOk 2
      ⟨514, 515, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_34 :
    b6r7b_02b_odBoxOk 2
      ⟨515, 516, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_35 :
    b6r7b_02b_odBoxOk 2
      ⟨516, 517, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_36 :
    b6r7b_02b_odBoxOk 2
      ⟨1034, 1035, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_37 :
    b6r7b_02b_odBoxOk 2
      ⟨1035, 1036, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_38 :
    b6r7b_02b_odBoxOk 2
      ⟨1036, 1037, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_39 :
    b6r7b_02b_odBoxOk 2
      ⟨1037, 1038, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_40 :
    b6r7b_02b_odBoxOk 2
      ⟨1038, 1039, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_41 :
    b6r7b_02b_odBoxOk 2
      ⟨1039, 1040, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_42 :
    b6r7b_02b_odBoxOk 2
      ⟨1040, 1041, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_43 :
    b6r7b_02b_odBoxOk 2
      ⟨1041, 1042, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_44 :
    b6r7b_02b_odBoxOk 2
      ⟨2084, 2085, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_45 :
    b6r7b_02b_odBoxOk 2
      ⟨2085, 2086, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_46 :
    b6r7b_02b_odBoxOk 2
      ⟨2086, 2087, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_47 :
    b6r7b_02b_odBoxOk 2
      ⟨2087, 2088, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_48 :
    b6r7b_02b_odBoxOk 2
      ⟨2088, 2089, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_49 :
    b6r7b_02b_odBoxOk 2
      ⟨2089, 2090, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_50 :
    b6r7b_02b_odBoxOk 2
      ⟨2090, 2091, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_51 :
    b6r7b_02b_odBoxOk 2
      ⟨2091, 2092, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_52 :
    b6r7b_02b_odBoxOk 2
      ⟨2092, 2093, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_53 :
    b6r7b_02b_odBoxOk 2
      ⟨2093, 2095, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_54 :
    b6r7b_02b_odBoxOk 2
      ⟨2095, 2097, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_55 :
    b6r7b_02b_odBoxOk 2
      ⟨2097, 2099, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_56 :
    b6r7b_02b_odBoxOk 2
      ⟨2099, 2101, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_57 :
    b6r7b_02b_odBoxOk 2
      ⟨2101, 2103, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_58 :
    b6r7b_02b_odBoxOk 2
      ⟨2103, 2105, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_59 :
    b6r7b_02b_odBoxOk 2
      ⟨2105, 2107, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_60 :
    b6r7b_02b_odBoxOk 2
      ⟨2107, 2111, 512, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_61 :
    b6r7b_02b_odBoxOk 2
      ⟨2111, 2115, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_62 :
    b6r7b_02b_odBoxOk 2
      ⟨2115, 2119, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_63 :
    b6r7b_02b_odBoxOk 2
      ⟨2119, 2123, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_64 :
    b6r7b_02b_odBoxOk 2
      ⟨2123, 2127, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_65 :
    b6r7b_02b_odBoxOk 2
      ⟨2127, 2131, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_66 :
    b6r7b_02b_odBoxOk 2
      ⟨2131, 2135, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_67 :
    b6r7b_02b_odBoxOk 2
      ⟨2135, 2139, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_68 :
    b6r7b_02b_odBoxOk 2
      ⟨2139, 2143, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_69 :
    b6r7b_02b_odBoxOk 2
      ⟨2143, 2147, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_70 :
    b6r7b_02b_odBoxOk 2
      ⟨2147, 2151, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_71 :
    b6r7b_02b_odBoxOk 2
      ⟨2151, 2159, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_72 :
    b6r7b_02b_odBoxOk 2
      ⟨2159, 2167, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_73 :
    b6r7b_02b_odBoxOk 2
      ⟨2167, 2175, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_74 :
    b6r7b_02b_odBoxOk 2
      ⟨2175, 2183, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_75 :
    b6r7b_02b_odBoxOk 2
      ⟨2183, 2191, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_76 :
    b6r7b_02b_odBoxOk 2
      ⟨2191, 2199, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_77 :
    b6r7b_02b_odBoxOk 2
      ⟨2199, 2207, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_78 :
    b6r7b_02b_odBoxOk 2
      ⟨2207, 2215, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_79 :
    b6r7b_02b_odBoxOk 2
      ⟨2215, 2223, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_80 :
    b6r7b_02b_odBoxOk 2
      ⟨2223, 2231, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_81 :
    b6r7b_02b_odBoxOk 2
      ⟨2231, 2239, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_82 :
    b6r7b_02b_odBoxOk 2
      ⟨2239, 2247, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_83 :
    b6r7b_02b_odBoxOk 2
      ⟨2247, 2255, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_84 :
    b6r7b_02b_odBoxOk 2
      ⟨2255, 2263, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_85 :
    b6r7b_02b_odBoxOk 2
      ⟨2263, 2271, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_86 :
    b6r7b_02b_odBoxOk 2
      ⟨2271, 2279, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_87 :
    b6r7b_02b_odBoxOk 2
      ⟨2279, 2287, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_88 :
    b6r7b_02b_odBoxOk 2
      ⟨2287, 2295, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_89 :
    b6r7b_02b_odBoxOk 2
      ⟨2295, 2303, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_90 :
    b6r7b_02b_odBoxOk 2
      ⟨2303, 2311, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_91 :
    b6r7b_02b_odBoxOk 2
      ⟨2311, 2319, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_92 :
    b6r7b_02b_odBoxOk 2
      ⟨2319, 2327, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_93 :
    b6r7b_02b_odBoxOk 2
      ⟨2327, 2335, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_94 :
    b6r7b_02b_odBoxOk 2
      ⟨2335, 2343, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_95 :
    b6r7b_02b_odBoxOk 2
      ⟨2343, 2351, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_96 :
    b6r7b_02b_odBoxOk 2
      ⟨2351, 2359, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_97 :
    b6r7b_02b_odBoxOk 2
      ⟨2359, 2367, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_98 :
    b6r7b_02b_odBoxOk 2
      ⟨2367, 2375, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_99 :
    b6r7b_02b_odBoxOk 2
      ⟨2375, 2383, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_100 :
    b6r7b_02b_odBoxOk 2
      ⟨2383, 2391, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_101 :
    b6r7b_02b_odBoxOk 2
      ⟨2391, 2399, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_102 :
    b6r7b_02b_odBoxOk 2
      ⟨2399, 2407, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_103 :
    b6r7b_02b_odBoxOk 2
      ⟨2407, 2415, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_104 :
    b6r7b_02b_odBoxOk 2
      ⟨2415, 2423, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_105 :
    b6r7b_02b_odBoxOk 2
      ⟨2423, 2431, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_106 :
    b6r7b_02b_odBoxOk 2
      ⟨2431, 2439, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_107 :
    b6r7b_02b_odBoxOk 2
      ⟨2439, 2447, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_108 :
    b6r7b_02b_odBoxOk 2
      ⟨2447, 2455, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_109 :
    b6r7b_02b_odBoxOk 2
      ⟨2455, 2463, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_110 :
    b6r7b_02b_odBoxOk 2
      ⟨2463, 2471, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_111 :
    b6r7b_02b_odBoxOk 2
      ⟨2471, 2479, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_112 :
    b6r7b_02b_odBoxOk 2
      ⟨2479, 2487, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_113 :
    b6r7b_02b_odBoxOk 2
      ⟨2487, 2495, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_114 :
    b6r7b_02b_odBoxOk 2
      ⟨2495, 2503, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_115 :
    b6r7b_02b_odBoxOk 2
      ⟨2503, 2511, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_116 :
    b6r7b_02b_odBoxOk 2
      ⟨2511, 2519, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_117 :
    b6r7b_02b_odBoxOk 2
      ⟨2519, 2527, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_118 :
    b6r7b_02b_odBoxOk 2
      ⟨2527, 2535, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_119 :
    b6r7b_02b_odBoxOk 2
      ⟨2535, 2543, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_120 :
    b6r7b_02b_odBoxOk 2
      ⟨2543, 2551, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_121 :
    b6r7b_02b_odBoxOk 2
      ⟨2551, 2559, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_122 :
    b6r7b_02b_odBoxOk 2
      ⟨2559, 2567, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_123 :
    b6r7b_02b_odBoxOk 2
      ⟨2567, 2575, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_124 :
    b6r7b_02b_odBoxOk 2
      ⟨2575, 2583, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_125 :
    b6r7b_02b_odBoxOk 2
      ⟨2583, 2591, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_126 :
    b6r7b_02b_odBoxOk 2
      ⟨2591, 2599, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_127 :
    b6r7b_02b_odBoxOk 2
      ⟨2599, 2607, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_128 :
    b6r7b_02b_odBoxOk 2
      ⟨2607, 2615, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_129 :
    b6r7b_02b_odBoxOk 2
      ⟨2615, 2623, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_130 :
    b6r7b_02b_odBoxOk 2
      ⟨2623, 2631, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_131 :
    b6r7b_02b_odBoxOk 2
      ⟨2631, 2639, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_132 :
    b6r7b_02b_odBoxOk 2
      ⟨2639, 2647, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_133 :
    b6r7b_02b_odBoxOk 2
      ⟨2647, 2655, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_134 :
    b6r7b_02b_odBoxOk 2
      ⟨2655, 2663, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_135 :
    b6r7b_02b_odBoxOk 2
      ⟨2663, 2671, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_136 :
    b6r7b_02b_odBoxOk 2
      ⟨2671, 2679, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_137 :
    b6r7b_02b_odBoxOk 2
      ⟨2679, 2687, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_138 :
    b6r7b_02b_odBoxOk 2
      ⟨2687, 2695, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_139 :
    b6r7b_02b_odBoxOk 2
      ⟨2695, 2703, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_140 :
    b6r7b_02b_odBoxOk 2
      ⟨2703, 2711, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_141 :
    b6r7b_02b_odBoxOk 2
      ⟨2711, 2719, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_142 :
    b6r7b_02b_odBoxOk 2
      ⟨2719, 2727, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_143 :
    b6r7b_02b_odBoxOk 2
      ⟨2727, 2735, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_144 :
    b6r7b_02b_odBoxOk 2
      ⟨2735, 2743, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_145 :
    b6r7b_02b_odBoxOk 2
      ⟨2743, 2751, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_146 :
    b6r7b_02b_odBoxOk 2
      ⟨2751, 2759, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_147 :
    b6r7b_02b_odBoxOk 2
      ⟨2759, 2767, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_148 :
    b6r7b_02b_odBoxOk 2
      ⟨2767, 2775, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_149 :
    b6r7b_02b_odBoxOk 2
      ⟨2775, 2783, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_150 :
    b6r7b_02b_odBoxOk 2
      ⟨2783, 2791, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_151 :
    b6r7b_02b_odBoxOk 2
      ⟨2791, 2799, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_152 :
    b6r7b_02b_odBoxOk 2
      ⟨2799, 2807, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_153 :
    b6r7b_02b_odBoxOk 2
      ⟨2807, 2815, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_154 :
    b6r7b_02b_odBoxOk 2
      ⟨2815, 2823, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_155 :
    b6r7b_02b_odBoxOk 2
      ⟨2823, 2831, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_156 :
    b6r7b_02b_odBoxOk 2
      ⟨2831, 2839, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_157 :
    b6r7b_02b_odBoxOk 2
      ⟨2839, 2847, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_158 :
    b6r7b_02b_odBoxOk 2
      ⟨2847, 2855, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_159 :
    b6r7b_02b_odBoxOk 2
      ⟨2855, 2863, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_160 :
    b6r7b_02b_odBoxOk 2
      ⟨2863, 2871, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_161 :
    b6r7b_02b_odBoxOk 2
      ⟨2871, 2879, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_162 :
    b6r7b_02b_odBoxOk 2
      ⟨2879, 2887, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_163 :
    b6r7b_02b_odBoxOk 2
      ⟨2887, 2895, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_164 :
    b6r7b_02b_odBoxOk 2
      ⟨2895, 2903, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_165 :
    b6r7b_02b_odBoxOk 2
      ⟨2903, 2919, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_166 :
    b6r7b_02b_odBoxOk 2
      ⟨2919, 2935, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_167 :
    b6r7b_02b_odBoxOk 2
      ⟨2935, 2951, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_168 :
    b6r7b_02b_odBoxOk 2
      ⟨2951, 2967, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_169 :
    b6r7b_02b_odBoxOk 2
      ⟨2967, 2983, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_170 :
    b6r7b_02b_odBoxOk 2
      ⟨2983, 2999, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_171 :
    b6r7b_02b_odBoxOk 2
      ⟨2999, 3015, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_172 :
    b6r7b_02b_odBoxOk 2
      ⟨3015, 3031, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_173 :
    b6r7b_02b_odBoxOk 2
      ⟨3031, 3047, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_174 :
    b6r7b_02b_odBoxOk 2
      ⟨3047, 3063, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_175 :
    b6r7b_02b_odBoxOk 2
      ⟨3063, 3079, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_176 :
    b6r7b_02b_odBoxOk 2
      ⟨3079, 3095, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_177 :
    b6r7b_02b_odBoxOk 2
      ⟨3095, 3111, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_178 :
    b6r7b_02b_odBoxOk 2
      ⟨3111, 3127, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_179 :
    b6r7b_02b_odBoxOk 2
      ⟨3127, 3143, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_180 :
    b6r7b_02b_odBoxOk 2
      ⟨3143, 3159, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_181 :
    b6r7b_02b_odBoxOk 2
      ⟨3159, 3175, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_182 :
    b6r7b_02b_odBoxOk 2
      ⟨3175, 3191, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_183 :
    b6r7b_02b_odBoxOk 2
      ⟨3191, 3207, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_184 :
    b6r7b_02b_odBoxOk 2
      ⟨3207, 3223, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_185 :
    b6r7b_02b_odBoxOk 2
      ⟨3223, 3239, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_186 :
    b6r7b_02b_odBoxOk 2
      ⟨3239, 3271, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_187 :
    b6r7b_02b_odBoxOk 2
      ⟨3271, 3303, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_188 :
    b6r7b_02b_odBoxOk 2
      ⟨3303, 3335, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_189 :
    b6r7b_02b_odBoxOk 2
      ⟨3335, 3367, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_190 :
    b6r7b_02b_odBoxOk 2
      ⟨3367, 3399, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_191 :
    b6r7b_02b_odBoxOk 2
      ⟨3399, 3431, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_192 :
    b6r7b_02b_odBoxOk 2
      ⟨3431, 3463, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_193 :
    b6r7b_02b_odBoxOk 2
      ⟨3463, 3495, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_194 :
    b6r7b_02b_odBoxOk 2
      ⟨3495, 3527, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_195 :
    b6r7b_02b_odBoxOk 2
      ⟨3527, 3559, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_196 :
    b6r7b_02b_odBoxOk 2
      ⟨3559, 3591, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_197 :
    b6r7b_02b_odBoxOk 2
      ⟨3591, 3623, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_198 :
    b6r7b_02b_odBoxOk 2
      ⟨3623, 3655, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_199 :
    b6r7b_02b_odBoxOk 2
      ⟨3655, 3687, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_200 :
    b6r7b_02b_odBoxOk 2
      ⟨3687, 3719, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_201 :
    b6r7b_02b_odBoxOk 2
      ⟨3719, 3751, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_202 :
    b6r7b_02b_odBoxOk 2
      ⟨3751, 3783, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_203 :
    b6r7b_02b_odBoxOk 2
      ⟨3783, 3815, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_204 :
    b6r7b_02b_odBoxOk 2
      ⟨3815, 3847, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_205 :
    b6r7b_02b_odBoxOk 2
      ⟨3847, 3879, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_206 :
    b6r7b_02b_odBoxOk 2
      ⟨3879, 3911, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_207 :
    b6r7b_02b_odBoxOk 2
      ⟨3911, 3943, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_208 :
    b6r7b_02b_odBoxOk 2
      ⟨3943, 3975, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_209 :
    b6r7b_02b_odBoxOk 2
      ⟨3975, 4039, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_210 :
    b6r7b_02b_odBoxOk 2
      ⟨4039, 4103, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_211 :
    b6r7b_02b_odBoxOk 2
      ⟨4103, 4167, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_212 :
    b6r7b_02b_odBoxOk 2
      ⟨4167, 4231, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_213 :
    b6r7b_02b_odBoxOk 2
      ⟨4231, 4295, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_214 :
    b6r7b_02b_odBoxOk 2
      ⟨4295, 4359, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_215 :
    b6r7b_02b_odBoxOk 2
      ⟨4359, 4423, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_216 :
    b6r7b_02b_odBoxOk 2
      ⟨4423, 4487, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_217 :
    b6r7b_02b_odBoxOk 2
      ⟨4487, 4551, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_218 :
    b6r7b_02b_odBoxOk 2
      ⟨4551, 4615, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_219 :
    b6r7b_02b_odBoxOk 2
      ⟨4615, 4679, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_220 :
    b6r7b_02b_odBoxOk 2
      ⟨4679, 4743, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_221 :
    b6r7b_02b_odBoxOk 2
      ⟨4743, 4807, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_222 :
    b6r7b_02b_odBoxOk 2
      ⟨4807, 4871, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_223 :
    b6r7b_02b_odBoxOk 2
      ⟨4871, 4935, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_224 :
    b6r7b_02b_odBoxOk 2
      ⟨4935, 4999, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_225 :
    b6r7b_02b_odBoxOk 2
      ⟨4999, 5063, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_226 :
    b6r7b_02b_odBoxOk 2
      ⟨5063, 5127, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_227 :
    b6r7b_02b_odBoxOk 2
      ⟨5127, 5191, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_228 :
    b6r7b_02b_odBoxOk 2
      ⟨5191, 5319, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_229 :
    b6r7b_02b_odBoxOk 2
      ⟨5319, 5447, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_230 :
    b6r7b_02b_odBoxOk 2
      ⟨5447, 5575, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_231 :
    b6r7b_02b_odBoxOk 2
      ⟨5575, 5703, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_232 :
    b6r7b_02b_odBoxOk 2
      ⟨5703, 5831, 512, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_233 :
    b6r7b_02b_odBoxOk 2
      ⟨5831, 5959, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_234 :
    b6r7b_02b_odBoxOk 2
      ⟨5959, 6087, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_235 :
    b6r7b_02b_odBoxOk 2
      ⟨6087, 6215, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_236 :
    b6r7b_02b_odBoxOk 2
      ⟨6215, 6343, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_237 :
    b6r7b_02b_odBoxOk 2
      ⟨6343, 6471, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_238 :
    b6r7b_02b_odBoxOk 2
      ⟨6471, 6599, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_239 :
    b6r7b_02b_odBoxOk 2
      ⟨6599, 6727, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_240 :
    b6r7b_02b_odBoxOk 2
      ⟨6727, 6855, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_241 :
    b6r7b_02b_odBoxOk 2
      ⟨6855, 6983, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_242 :
    b6r7b_02b_odBoxOk 2
      ⟨6983, 7111, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_243 :
    b6r7b_02b_odBoxOk 2
      ⟨7111, 7239, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_244 :
    b6r7b_02b_odBoxOk 2
      ⟨7239, 7495, 512, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_245 :
    b6r7b_02b_odBoxOk 2
      ⟨7495, 7751, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_246 :
    b6r7b_02b_odBoxOk 2
      ⟨7751, 8007, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_247 :
    b6r7b_02b_odBoxOk 2
      ⟨8007, 8263, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_248 :
    b6r7b_02b_odBoxOk 2
      ⟨8263, 8519, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_249 :
    b6r7b_02b_odBoxOk 2
      ⟨8519, 8775, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_250 :
    b6r7b_02b_odBoxOk 2
      ⟨8775, 9031, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_251 :
    b6r7b_02b_odBoxOk 2
      ⟨9031, 9287, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_252 :
    b6r7b_02b_odBoxOk 2
      ⟨9287, 9543, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_253 :
    b6r7b_02b_odBoxOk 2
      ⟨9543, 9799, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_254 :
    b6r7b_02b_odBoxOk 2
      ⟨9799, 10055, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_255 :
    b6r7b_02b_odBoxOk 2
      ⟨10055, 10311, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_256 :
    b6r7b_02b_odBoxOk 2
      ⟨10311, 10567, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_257 :
    b6r7b_02b_odBoxOk 2
      ⟨10567, 10823, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_258 :
    b6r7b_02b_odBoxOk 2
      ⟨10823, 11335, 512, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_259 :
    b6r7b_02b_odBoxOk 2
      ⟨11335, 11847, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_260 :
    b6r7b_02b_odBoxOk 2
      ⟨11847, 12359, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_261 :
    b6r7b_02b_odBoxOk 2
      ⟨12359, 12871, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_262 :
    b6r7b_02b_odBoxOk 2
      ⟨12871, 13383, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_263 :
    b6r7b_02b_odBoxOk 2
      ⟨13383, 13895, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_264 :
    b6r7b_02b_odBoxOk 2
      ⟨13895, 14407, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_265 :
    b6r7b_02b_odBoxOk 2
      ⟨14407, 14919, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_266 :
    b6r7b_02b_odBoxOk 2
      ⟨14919, 15431, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_267 :
    b6r7b_02b_odBoxOk 2
      ⟨15431, 15943, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_268 :
    b6r7b_02b_odBoxOk 2
      ⟨15943, 16455, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_269 :
    b6r7b_02b_odBoxOk 2
      ⟨16455, 16967, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_270 :
    b6r7b_02b_odBoxOk 2
      ⟨16967, 17479, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_271 :
    b6r7b_02b_odBoxOk 2
      ⟨17479, 17991, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_272 :
    b6r7b_02b_odBoxOk 2
      ⟨17991, 19015, 512, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_273 :
    b6r7b_02b_odBoxOk 2
      ⟨19015, 20039, 512, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_274 :
    b6r7b_02b_odBoxOk 2
      ⟨20039, 21063, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_275 :
    b6r7b_02b_odBoxOk 2
      ⟨21063, 22087, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_276 :
    b6r7b_02b_odBoxOk 2
      ⟨22087, 23111, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_277 :
    b6r7b_02b_odBoxOk 2
      ⟨46222, 47687, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_278 :
    b6r7b_02b_odBoxOk 2
      ⟨47687, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 2
      48 1
      2107 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 2
      48 1
      3 1 (b6r7b_02b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_59 <|
  hr
private theorem b6r7b_02b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 2
      48 1
      2543 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 2
      48 1
      2107 512 (b6r7b_02b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_119 <|
  hr
private theorem b6r7b_02b_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 2
      48 1
      3143 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 2
      48 1
      2543 512 (b6r7b_02b_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_179 <|
  hr
private theorem b6r7b_02b_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 2
      48 1
      6727 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 2
      48 1
      3143 512 (b6r7b_02b_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_239 <|
  hr
private theorem b6r7b_02b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 2
      48 1
      6727 512 b6r7b_02b_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od2_278 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r7b_02b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 2
      48 1
      3 1 b6r7b_02b_od2_boxes = true :=
  b6r7b_02b_od2_ok_s0 <|
  b6r7b_02b_od2_ok_s1 <|
  b6r7b_02b_od2_ok_s2 <|
  b6r7b_02b_od2_ok_s3 <|
  b6r7b_02b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
