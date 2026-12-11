/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404bbabaCore

/-!
# Mixed Odd Chunk 2 for `[0.516875,0.517]x[1.39,1.390125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9t04_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_04bbaba_od2_0 :
    m9t04_04bbaba_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_1 :
    m9t04_04bbaba_odBoxOk 2
      ⟨25, 26, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_2 :
    m9t04_04bbaba_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_3 :
    m9t04_04bbaba_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_4 :
    m9t04_04bbaba_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_5 :
    m9t04_04bbaba_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_6 :
    m9t04_04bbaba_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_7 :
    m9t04_04bbaba_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_8 :
    m9t04_04bbaba_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_9 :
    m9t04_04bbaba_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_10 :
    m9t04_04bbaba_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_11 :
    m9t04_04bbaba_odBoxOk 2
      ⟨117, 118, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_12 :
    m9t04_04bbaba_odBoxOk 2
      ⟨118, 119, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_13 :
    m9t04_04bbaba_odBoxOk 2
      ⟨119, 120, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_14 :
    m9t04_04bbaba_odBoxOk 2
      ⟨120, 121, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_15 :
    m9t04_04bbaba_odBoxOk 2
      ⟨121, 122, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_16 :
    m9t04_04bbaba_odBoxOk 2
      ⟨244, 245, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_17 :
    m9t04_04bbaba_odBoxOk 2
      ⟨245, 246, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_18 :
    m9t04_04bbaba_odBoxOk 2
      ⟨246, 247, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_19 :
    m9t04_04bbaba_odBoxOk 2
      ⟨247, 248, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_20 :
    m9t04_04bbaba_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_21 :
    m9t04_04bbaba_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_22 :
    m9t04_04bbaba_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_23 :
    m9t04_04bbaba_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_24 :
    m9t04_04bbaba_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_25 :
    m9t04_04bbaba_odBoxOk 2
      ⟨253, 254, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_26 :
    m9t04_04bbaba_odBoxOk 2
      ⟨254, 255, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_27 :
    m9t04_04bbaba_odBoxOk 2
      ⟨510, 511, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_28 :
    m9t04_04bbaba_odBoxOk 2
      ⟨511, 512, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_29 :
    m9t04_04bbaba_odBoxOk 2
      ⟨512, 513, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_30 :
    m9t04_04bbaba_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_31 :
    m9t04_04bbaba_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_32 :
    m9t04_04bbaba_odBoxOk 2
      ⟨515, 516, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_33 :
    m9t04_04bbaba_odBoxOk 2
      ⟨516, 517, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_34 :
    m9t04_04bbaba_odBoxOk 2
      ⟨517, 518, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_35 :
    m9t04_04bbaba_odBoxOk 2
      ⟨1036, 1037, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_36 :
    m9t04_04bbaba_odBoxOk 2
      ⟨1037, 1038, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_37 :
    m9t04_04bbaba_odBoxOk 2
      ⟨1038, 1039, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_38 :
    m9t04_04bbaba_odBoxOk 2
      ⟨1039, 1040, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_39 :
    m9t04_04bbaba_odBoxOk 2
      ⟨1040, 1041, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_40 :
    m9t04_04bbaba_odBoxOk 2
      ⟨1041, 1042, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_41 :
    m9t04_04bbaba_odBoxOk 2
      ⟨1042, 1043, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_42 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2086, 2087, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_43 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2087, 2088, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_44 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2088, 2089, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_45 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2089, 2090, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_46 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2090, 2091, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_47 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2091, 2092, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_48 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2092, 2093, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_49 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2093, 2094, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_50 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2094, 2095, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_51 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2095, 2097, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_52 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2097, 2099, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_53 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2099, 2101, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_54 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2101, 2103, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_55 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2103, 2105, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_56 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2105, 2107, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_57 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2107, 2109, 512, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_58 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2109, 2113, 512, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_59 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2113, 2117, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_60 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2117, 2121, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_61 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2121, 2125, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_62 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2125, 2129, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_63 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2129, 2133, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_64 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2133, 2137, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_65 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2137, 2141, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_66 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2141, 2145, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_67 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2145, 2149, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_68 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2149, 2157, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_69 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2157, 2165, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_70 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2165, 2173, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_71 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2173, 2181, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_72 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2181, 2189, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_73 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2189, 2197, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_74 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2197, 2205, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_75 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2205, 2213, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_76 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2213, 2221, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_77 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2221, 2229, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_78 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2229, 2237, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_79 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2237, 2245, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_80 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2245, 2253, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_81 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2253, 2261, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_82 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2261, 2269, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_83 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2269, 2277, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_84 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2277, 2285, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_85 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2285, 2293, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_86 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2293, 2301, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_87 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2301, 2309, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_88 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2309, 2317, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_89 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2317, 2325, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_90 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2325, 2333, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_91 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2333, 2349, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_92 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2349, 2365, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_93 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2365, 2381, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_94 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2381, 2397, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_95 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2397, 2413, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_96 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2413, 2429, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_97 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2429, 2445, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_98 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2445, 2461, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_99 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2461, 2477, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_100 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2477, 2493, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_101 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2493, 2509, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_102 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2509, 2517, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_103 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2517, 2525, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_104 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2525, 2533, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_105 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2533, 2541, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_106 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2541, 2549, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_107 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2549, 2557, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_108 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2557, 2565, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_109 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2565, 2573, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_110 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2573, 2581, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_111 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2581, 2589, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_112 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2589, 2597, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_113 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2597, 2605, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_114 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2605, 2613, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_115 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2613, 2621, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_116 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2621, 2629, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_117 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2629, 2637, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_118 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2637, 2645, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_119 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2645, 2653, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_120 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2653, 2661, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_121 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2661, 2669, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_122 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2669, 2677, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_123 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2677, 2685, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_124 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2685, 2693, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_125 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2693, 2701, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_126 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2701, 2709, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_127 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2709, 2717, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_128 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2717, 2725, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_129 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2725, 2733, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_130 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2733, 2741, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_131 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2741, 2749, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_132 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2749, 2757, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_133 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2757, 2765, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_134 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2765, 2773, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_135 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2773, 2781, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_136 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2781, 2789, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_137 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2789, 2797, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_138 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2797, 2805, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_139 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2805, 2813, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_140 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2813, 2821, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_141 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2821, 2829, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_142 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2829, 2837, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_143 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2837, 2845, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_144 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2845, 2853, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_145 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2853, 2861, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_146 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2861, 2869, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_147 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2869, 2877, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_148 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2877, 2885, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_149 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2885, 2893, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_150 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2893, 2901, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_151 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2901, 2909, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_152 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2909, 2917, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_153 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2917, 2925, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_154 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2925, 2933, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_155 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2933, 2941, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_156 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2941, 2949, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_157 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2949, 2957, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_158 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2957, 2965, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_159 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2965, 2973, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_160 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2973, 2989, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_161 :
    m9t04_04bbaba_odBoxOk 2
      ⟨2989, 3005, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_162 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3005, 3021, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_163 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3021, 3037, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_164 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3037, 3053, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_165 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3053, 3069, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_166 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3069, 3085, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_167 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3085, 3101, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_168 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3101, 3117, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_169 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3117, 3133, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_170 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3133, 3149, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_171 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3149, 3165, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_172 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3165, 3181, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_173 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3181, 3197, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_174 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3197, 3213, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_175 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3213, 3229, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_176 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3229, 3245, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_177 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3245, 3261, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_178 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3261, 3277, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_179 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3277, 3309, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_180 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3309, 3341, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_181 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3341, 3373, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_182 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3373, 3405, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_183 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3405, 3437, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_184 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3437, 3469, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_185 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3469, 3501, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_186 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3501, 3533, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_187 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3533, 3565, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_188 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3565, 3597, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_189 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3597, 3629, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_190 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3629, 3661, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_191 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3661, 3693, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_192 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3693, 3725, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_193 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3725, 3757, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_194 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3757, 3789, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_195 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3789, 3821, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_196 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3821, 3853, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_197 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3853, 3885, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_198 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3885, 3917, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_199 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3917, 3949, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_200 :
    m9t04_04bbaba_odBoxOk 2
      ⟨3949, 4013, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_201 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4013, 4077, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_202 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4077, 4141, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_203 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4141, 4205, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_204 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4205, 4269, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_205 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4269, 4333, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_206 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4333, 4397, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_207 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4397, 4461, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_208 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4461, 4525, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_209 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4525, 4589, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_210 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4589, 4653, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_211 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4653, 4717, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_212 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4717, 4781, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_213 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4781, 4845, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_214 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4845, 4909, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_215 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4909, 4973, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_216 :
    m9t04_04bbaba_odBoxOk 2
      ⟨4973, 5037, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_217 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5037, 5101, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_218 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5101, 5165, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_219 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5165, 5229, 512, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_220 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5229, 5293, 512, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_221 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5293, 5357, 512, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_222 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5357, 5485, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_223 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5485, 5613, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_224 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5613, 5741, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_225 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5741, 5869, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_226 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5869, 5997, 512, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_227 :
    m9t04_04bbaba_odBoxOk 2
      ⟨5997, 6125, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_228 :
    m9t04_04bbaba_odBoxOk 2
      ⟨6125, 6253, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_229 :
    m9t04_04bbaba_odBoxOk 2
      ⟨6253, 6381, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_230 :
    m9t04_04bbaba_odBoxOk 2
      ⟨6381, 6509, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_231 :
    m9t04_04bbaba_odBoxOk 2
      ⟨6509, 6637, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_232 :
    m9t04_04bbaba_odBoxOk 2
      ⟨6637, 6765, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_233 :
    m9t04_04bbaba_odBoxOk 2
      ⟨6765, 6893, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_234 :
    m9t04_04bbaba_odBoxOk 2
      ⟨6893, 7021, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_235 :
    m9t04_04bbaba_odBoxOk 2
      ⟨7021, 7149, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_236 :
    m9t04_04bbaba_odBoxOk 2
      ⟨7149, 7277, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_237 :
    m9t04_04bbaba_odBoxOk 2
      ⟨7277, 7405, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_238 :
    m9t04_04bbaba_odBoxOk 2
      ⟨7405, 7533, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_239 :
    m9t04_04bbaba_odBoxOk 2
      ⟨7533, 7661, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_240 :
    m9t04_04bbaba_odBoxOk 2
      ⟨7661, 7789, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_241 :
    m9t04_04bbaba_odBoxOk 2
      ⟨7789, 8045, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_242 :
    m9t04_04bbaba_odBoxOk 2
      ⟨8045, 8301, 512, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_243 :
    m9t04_04bbaba_odBoxOk 2
      ⟨8301, 8557, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_244 :
    m9t04_04bbaba_odBoxOk 2
      ⟨8557, 8813, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_245 :
    m9t04_04bbaba_odBoxOk 2
      ⟨8813, 9069, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_246 :
    m9t04_04bbaba_odBoxOk 2
      ⟨9069, 9325, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_247 :
    m9t04_04bbaba_odBoxOk 2
      ⟨9325, 9581, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_248 :
    m9t04_04bbaba_odBoxOk 2
      ⟨9581, 9837, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_249 :
    m9t04_04bbaba_odBoxOk 2
      ⟨9837, 10093, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_250 :
    m9t04_04bbaba_odBoxOk 2
      ⟨10093, 10349, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_251 :
    m9t04_04bbaba_odBoxOk 2
      ⟨10349, 10605, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_252 :
    m9t04_04bbaba_odBoxOk 2
      ⟨10605, 10861, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_253 :
    m9t04_04bbaba_odBoxOk 2
      ⟨10861, 11117, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_254 :
    m9t04_04bbaba_odBoxOk 2
      ⟨11117, 11373, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_255 :
    m9t04_04bbaba_odBoxOk 2
      ⟨11373, 11629, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_256 :
    m9t04_04bbaba_odBoxOk 2
      ⟨11629, 11885, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_257 :
    m9t04_04bbaba_odBoxOk 2
      ⟨11885, 12397, 512, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_258 :
    m9t04_04bbaba_odBoxOk 2
      ⟨12397, 12909, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_259 :
    m9t04_04bbaba_odBoxOk 2
      ⟨12909, 13421, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_260 :
    m9t04_04bbaba_odBoxOk 2
      ⟨13421, 13933, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_261 :
    m9t04_04bbaba_odBoxOk 2
      ⟨13933, 14445, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_262 :
    m9t04_04bbaba_odBoxOk 2
      ⟨14445, 14957, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_263 :
    m9t04_04bbaba_odBoxOk 2
      ⟨14957, 15469, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_264 :
    m9t04_04bbaba_odBoxOk 2
      ⟨15469, 15981, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_265 :
    m9t04_04bbaba_odBoxOk 2
      ⟨15981, 16493, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_266 :
    m9t04_04bbaba_odBoxOk 2
      ⟨16493, 17005, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_267 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17005, 17517, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_268 :
    m9t04_04bbaba_odBoxOk 2
      ⟨17517, 18029, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_269 :
    m9t04_04bbaba_odBoxOk 2
      ⟨18029, 18541, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_270 :
    m9t04_04bbaba_odBoxOk 2
      ⟨18541, 19053, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_271 :
    m9t04_04bbaba_odBoxOk 2
      ⟨19053, 19565, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_272 :
    m9t04_04bbaba_odBoxOk 2
      ⟨19565, 20589, 512, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_273 :
    m9t04_04bbaba_odBoxOk 2
      ⟨20589, 21613, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_274 :
    m9t04_04bbaba_odBoxOk 2
      ⟨21613, 22637, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_275 :
    m9t04_04bbaba_odBoxOk 2
      ⟨45274, 47213, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_276 :
    m9t04_04bbaba_odBoxOk 2
      ⟨47213, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 2
      48 1
      2117 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 2
      48 1
      3 1 (m9t04_04bbaba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_59 <|
  hr
private theorem m9t04_04bbaba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 2
      48 1
      2653 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 2
      48 1
      2117 512 (m9t04_04bbaba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_119 <|
  hr
private theorem m9t04_04bbaba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 2
      48 1
      3309 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 2
      48 1
      2653 512 (m9t04_04bbaba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_179 <|
  hr
private theorem m9t04_04bbaba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 2
      48 1
      7661 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 2
      48 1
      3309 512 (m9t04_04bbaba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_239 <|
  hr
private theorem m9t04_04bbaba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 2
      48 1
      7661 512 m9t04_04bbaba_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaba_od2_276 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t04_04bbaba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaba_pPos m9t04_04bbaba_pNeg m9t04_04bbaba_pPosCol m9t04_04bbaba_pNegCol
      4135 4136 11120 11121 8000 2
      48 1
      3 1 m9t04_04bbaba_od2_boxes = true :=
  m9t04_04bbaba_od2_ok_s0 <|
  m9t04_04bbaba_od2_ok_s1 <|
  m9t04_04bbaba_od2_ok_s2 <|
  m9t04_04bbaba_od2_ok_s3 <|
  m9t04_04bbaba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
