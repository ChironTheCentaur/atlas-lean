/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07bbCore

/-!
# Mixed Odd Chunk 2 for `[0.514625,0.515]x[1.379297,1.38]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7hbbr_07bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_07bb_od2_0 :
    m7hbbr_07bb_odBoxOk 2
      ⟨48, 49, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_1 :
    m7hbbr_07bb_odBoxOk 2
      ⟨98, 99, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_2 :
    m7hbbr_07bb_odBoxOk 2
      ⟨99, 100, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_3 :
    m7hbbr_07bb_odBoxOk 2
      ⟨100, 101, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_4 :
    m7hbbr_07bb_odBoxOk 2
      ⟨101, 102, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_5 :
    m7hbbr_07bb_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_6 :
    m7hbbr_07bb_odBoxOk 2
      ⟨103, 104, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_7 :
    m7hbbr_07bb_odBoxOk 2
      ⟨104, 105, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_8 :
    m7hbbr_07bb_odBoxOk 2
      ⟨105, 106, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_9 :
    m7hbbr_07bb_odBoxOk 2
      ⟨106, 107, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_10 :
    m7hbbr_07bb_odBoxOk 2
      ⟨214, 215, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_11 :
    m7hbbr_07bb_odBoxOk 2
      ⟨215, 216, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_12 :
    m7hbbr_07bb_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_13 :
    m7hbbr_07bb_odBoxOk 2
      ⟨217, 218, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_14 :
    m7hbbr_07bb_odBoxOk 2
      ⟨218, 219, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_15 :
    m7hbbr_07bb_odBoxOk 2
      ⟨219, 220, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_16 :
    m7hbbr_07bb_odBoxOk 2
      ⟨220, 221, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_17 :
    m7hbbr_07bb_odBoxOk 2
      ⟨221, 222, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_18 :
    m7hbbr_07bb_odBoxOk 2
      ⟨222, 223, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_19 :
    m7hbbr_07bb_odBoxOk 2
      ⟨223, 224, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_20 :
    m7hbbr_07bb_odBoxOk 2
      ⟨448, 449, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_21 :
    m7hbbr_07bb_odBoxOk 2
      ⟨449, 450, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_22 :
    m7hbbr_07bb_odBoxOk 2
      ⟨450, 451, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_23 :
    m7hbbr_07bb_odBoxOk 2
      ⟨451, 452, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_24 :
    m7hbbr_07bb_odBoxOk 2
      ⟨452, 453, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_25 :
    m7hbbr_07bb_odBoxOk 2
      ⟨453, 454, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_26 :
    m7hbbr_07bb_odBoxOk 2
      ⟨454, 455, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_27 :
    m7hbbr_07bb_odBoxOk 2
      ⟨455, 456, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_28 :
    m7hbbr_07bb_odBoxOk 2
      ⟨456, 457, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_29 :
    m7hbbr_07bb_odBoxOk 2
      ⟨457, 458, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_30 :
    m7hbbr_07bb_odBoxOk 2
      ⟨458, 459, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_31 :
    m7hbbr_07bb_odBoxOk 2
      ⟨918, 919, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_32 :
    m7hbbr_07bb_odBoxOk 2
      ⟨919, 920, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_33 :
    m7hbbr_07bb_odBoxOk 2
      ⟨920, 921, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_34 :
    m7hbbr_07bb_odBoxOk 2
      ⟨921, 922, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_35 :
    m7hbbr_07bb_odBoxOk 2
      ⟨922, 923, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_36 :
    m7hbbr_07bb_odBoxOk 2
      ⟨923, 924, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_37 :
    m7hbbr_07bb_odBoxOk 2
      ⟨924, 925, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_38 :
    m7hbbr_07bb_odBoxOk 2
      ⟨925, 926, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_39 :
    m7hbbr_07bb_odBoxOk 2
      ⟨926, 927, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_40 :
    m7hbbr_07bb_odBoxOk 2
      ⟨927, 928, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_41 :
    m7hbbr_07bb_odBoxOk 2
      ⟨928, 929, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_42 :
    m7hbbr_07bb_odBoxOk 2
      ⟨929, 930, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_43 :
    m7hbbr_07bb_odBoxOk 2
      ⟨930, 931, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_44 :
    m7hbbr_07bb_odBoxOk 2
      ⟨931, 932, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_45 :
    m7hbbr_07bb_odBoxOk 2
      ⟨932, 933, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_46 :
    m7hbbr_07bb_odBoxOk 2
      ⟨933, 934, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_47 :
    m7hbbr_07bb_odBoxOk 2
      ⟨934, 935, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_48 :
    m7hbbr_07bb_odBoxOk 2
      ⟨935, 936, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_49 :
    m7hbbr_07bb_odBoxOk 2
      ⟨936, 937, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_50 :
    m7hbbr_07bb_odBoxOk 2
      ⟨937, 938, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_51 :
    m7hbbr_07bb_odBoxOk 2
      ⟨938, 939, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_52 :
    m7hbbr_07bb_odBoxOk 2
      ⟨939, 940, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_53 :
    m7hbbr_07bb_odBoxOk 2
      ⟨940, 941, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_54 :
    m7hbbr_07bb_odBoxOk 2
      ⟨941, 942, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_55 :
    m7hbbr_07bb_odBoxOk 2
      ⟨942, 943, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_56 :
    m7hbbr_07bb_odBoxOk 2
      ⟨943, 944, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_57 :
    m7hbbr_07bb_odBoxOk 2
      ⟨944, 945, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_58 :
    m7hbbr_07bb_odBoxOk 2
      ⟨945, 946, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_59 :
    m7hbbr_07bb_odBoxOk 2
      ⟨946, 947, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_60 :
    m7hbbr_07bb_odBoxOk 2
      ⟨947, 948, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_61 :
    m7hbbr_07bb_odBoxOk 2
      ⟨948, 949, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_62 :
    m7hbbr_07bb_odBoxOk 2
      ⟨949, 950, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_63 :
    m7hbbr_07bb_odBoxOk 2
      ⟨950, 951, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_64 :
    m7hbbr_07bb_odBoxOk 2
      ⟨951, 952, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_65 :
    m7hbbr_07bb_odBoxOk 2
      ⟨952, 953, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_66 :
    m7hbbr_07bb_odBoxOk 2
      ⟨953, 954, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_67 :
    m7hbbr_07bb_odBoxOk 2
      ⟨954, 955, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_68 :
    m7hbbr_07bb_odBoxOk 2
      ⟨955, 956, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_69 :
    m7hbbr_07bb_odBoxOk 2
      ⟨956, 957, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_70 :
    m7hbbr_07bb_odBoxOk 2
      ⟨957, 958, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_71 :
    m7hbbr_07bb_odBoxOk 2
      ⟨958, 959, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_72 :
    m7hbbr_07bb_odBoxOk 2
      ⟨959, 960, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_73 :
    m7hbbr_07bb_odBoxOk 2
      ⟨960, 961, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_74 :
    m7hbbr_07bb_odBoxOk 2
      ⟨961, 962, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_75 :
    m7hbbr_07bb_odBoxOk 2
      ⟨962, 963, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_76 :
    m7hbbr_07bb_odBoxOk 2
      ⟨963, 964, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_77 :
    m7hbbr_07bb_odBoxOk 2
      ⟨964, 965, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_78 :
    m7hbbr_07bb_odBoxOk 2
      ⟨965, 966, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_79 :
    m7hbbr_07bb_odBoxOk 2
      ⟨966, 967, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_80 :
    m7hbbr_07bb_odBoxOk 2
      ⟨967, 968, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_81 :
    m7hbbr_07bb_odBoxOk 2
      ⟨968, 969, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_82 :
    m7hbbr_07bb_odBoxOk 2
      ⟨969, 970, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_83 :
    m7hbbr_07bb_odBoxOk 2
      ⟨970, 971, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_84 :
    m7hbbr_07bb_odBoxOk 2
      ⟨971, 972, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_85 :
    m7hbbr_07bb_odBoxOk 2
      ⟨972, 973, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_86 :
    m7hbbr_07bb_odBoxOk 2
      ⟨973, 974, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_87 :
    m7hbbr_07bb_odBoxOk 2
      ⟨974, 975, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_88 :
    m7hbbr_07bb_odBoxOk 2
      ⟨975, 976, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_89 :
    m7hbbr_07bb_odBoxOk 2
      ⟨976, 977, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_90 :
    m7hbbr_07bb_odBoxOk 2
      ⟨977, 978, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_91 :
    m7hbbr_07bb_odBoxOk 2
      ⟨978, 979, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_92 :
    m7hbbr_07bb_odBoxOk 2
      ⟨979, 980, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_93 :
    m7hbbr_07bb_odBoxOk 2
      ⟨980, 981, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_94 :
    m7hbbr_07bb_odBoxOk 2
      ⟨981, 982, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_95 :
    m7hbbr_07bb_odBoxOk 2
      ⟨982, 983, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_96 :
    m7hbbr_07bb_odBoxOk 2
      ⟨983, 984, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_97 :
    m7hbbr_07bb_odBoxOk 2
      ⟨984, 985, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_98 :
    m7hbbr_07bb_odBoxOk 2
      ⟨985, 986, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_99 :
    m7hbbr_07bb_odBoxOk 2
      ⟨986, 987, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_100 :
    m7hbbr_07bb_odBoxOk 2
      ⟨987, 988, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_101 :
    m7hbbr_07bb_odBoxOk 2
      ⟨988, 989, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_102 :
    m7hbbr_07bb_odBoxOk 2
      ⟨989, 990, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_103 :
    m7hbbr_07bb_odBoxOk 2
      ⟨990, 991, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_104 :
    m7hbbr_07bb_odBoxOk 2
      ⟨991, 992, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_105 :
    m7hbbr_07bb_odBoxOk 2
      ⟨992, 993, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_106 :
    m7hbbr_07bb_odBoxOk 2
      ⟨993, 994, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_107 :
    m7hbbr_07bb_odBoxOk 2
      ⟨994, 995, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_108 :
    m7hbbr_07bb_odBoxOk 2
      ⟨995, 996, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_109 :
    m7hbbr_07bb_odBoxOk 2
      ⟨996, 997, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_110 :
    m7hbbr_07bb_odBoxOk 2
      ⟨997, 998, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_111 :
    m7hbbr_07bb_odBoxOk 2
      ⟨998, 999, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_112 :
    m7hbbr_07bb_odBoxOk 2
      ⟨999, 1000, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_113 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1000, 1001, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_114 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1001, 1002, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_115 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1002, 1003, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_116 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1003, 1004, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_117 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1004, 1005, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_118 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1005, 1006, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_119 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1006, 1007, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_120 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1007, 1008, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_121 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1008, 1009, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_122 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1009, 1010, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_123 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1010, 1011, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_124 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1011, 1012, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_125 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1012, 1013, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_126 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1013, 1014, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_127 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1014, 1015, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_128 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1015, 1016, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_129 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1016, 1017, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_130 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1017, 1018, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_131 :
    m7hbbr_07bb_odBoxOk 2
      ⟨509, 510, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_132 :
    m7hbbr_07bb_odBoxOk 2
      ⟨510, 511, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_133 :
    m7hbbr_07bb_odBoxOk 2
      ⟨511, 512, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_134 :
    m7hbbr_07bb_odBoxOk 2
      ⟨512, 513, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_135 :
    m7hbbr_07bb_odBoxOk 2
      ⟨513, 514, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_136 :
    m7hbbr_07bb_odBoxOk 2
      ⟨514, 515, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_137 :
    m7hbbr_07bb_odBoxOk 2
      ⟨515, 516, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_138 :
    m7hbbr_07bb_odBoxOk 2
      ⟨516, 517, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_139 :
    m7hbbr_07bb_odBoxOk 2
      ⟨517, 518, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_140 :
    m7hbbr_07bb_odBoxOk 2
      ⟨518, 519, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_141 :
    m7hbbr_07bb_odBoxOk 2
      ⟨519, 520, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_142 :
    m7hbbr_07bb_odBoxOk 2
      ⟨520, 521, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_143 :
    m7hbbr_07bb_odBoxOk 2
      ⟨521, 522, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_144 :
    m7hbbr_07bb_odBoxOk 2
      ⟨522, 523, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_145 :
    m7hbbr_07bb_odBoxOk 2
      ⟨523, 524, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_146 :
    m7hbbr_07bb_odBoxOk 2
      ⟨524, 525, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_147 :
    m7hbbr_07bb_odBoxOk 2
      ⟨525, 526, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_148 :
    m7hbbr_07bb_odBoxOk 2
      ⟨526, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_149 :
    m7hbbr_07bb_odBoxOk 2
      ⟨527, 528, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_150 :
    m7hbbr_07bb_odBoxOk 2
      ⟨528, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_151 :
    m7hbbr_07bb_odBoxOk 2
      ⟨529, 530, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_152 :
    m7hbbr_07bb_odBoxOk 2
      ⟨530, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_153 :
    m7hbbr_07bb_odBoxOk 2
      ⟨531, 532, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_154 :
    m7hbbr_07bb_odBoxOk 2
      ⟨532, 533, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_155 :
    m7hbbr_07bb_odBoxOk 2
      ⟨533, 534, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_156 :
    m7hbbr_07bb_odBoxOk 2
      ⟨534, 535, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_157 :
    m7hbbr_07bb_odBoxOk 2
      ⟨535, 536, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_158 :
    m7hbbr_07bb_odBoxOk 2
      ⟨536, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_159 :
    m7hbbr_07bb_odBoxOk 2
      ⟨537, 538, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_160 :
    m7hbbr_07bb_odBoxOk 2
      ⟨538, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_161 :
    m7hbbr_07bb_odBoxOk 2
      ⟨539, 540, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_162 :
    m7hbbr_07bb_odBoxOk 2
      ⟨540, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_163 :
    m7hbbr_07bb_odBoxOk 2
      ⟨541, 542, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_164 :
    m7hbbr_07bb_odBoxOk 2
      ⟨542, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_165 :
    m7hbbr_07bb_odBoxOk 2
      ⟨543, 544, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_166 :
    m7hbbr_07bb_odBoxOk 2
      ⟨544, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_167 :
    m7hbbr_07bb_odBoxOk 2
      ⟨545, 546, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_168 :
    m7hbbr_07bb_odBoxOk 2
      ⟨546, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_169 :
    m7hbbr_07bb_odBoxOk 2
      ⟨547, 548, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_170 :
    m7hbbr_07bb_odBoxOk 2
      ⟨548, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_171 :
    m7hbbr_07bb_odBoxOk 2
      ⟨549, 550, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_172 :
    m7hbbr_07bb_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_173 :
    m7hbbr_07bb_odBoxOk 2
      ⟨551, 553, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_174 :
    m7hbbr_07bb_odBoxOk 2
      ⟨553, 555, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_175 :
    m7hbbr_07bb_odBoxOk 2
      ⟨555, 557, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_176 :
    m7hbbr_07bb_odBoxOk 2
      ⟨557, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_177 :
    m7hbbr_07bb_odBoxOk 2
      ⟨559, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_178 :
    m7hbbr_07bb_odBoxOk 2
      ⟨561, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_179 :
    m7hbbr_07bb_odBoxOk 2
      ⟨563, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_180 :
    m7hbbr_07bb_odBoxOk 2
      ⟨565, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_181 :
    m7hbbr_07bb_odBoxOk 2
      ⟨567, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_182 :
    m7hbbr_07bb_odBoxOk 2
      ⟨569, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_183 :
    m7hbbr_07bb_odBoxOk 2
      ⟨571, 573, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_184 :
    m7hbbr_07bb_odBoxOk 2
      ⟨573, 575, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_185 :
    m7hbbr_07bb_odBoxOk 2
      ⟨575, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_186 :
    m7hbbr_07bb_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_187 :
    m7hbbr_07bb_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_188 :
    m7hbbr_07bb_odBoxOk 2
      ⟨581, 583, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_189 :
    m7hbbr_07bb_odBoxOk 2
      ⟨583, 585, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_190 :
    m7hbbr_07bb_odBoxOk 2
      ⟨585, 587, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_191 :
    m7hbbr_07bb_odBoxOk 2
      ⟨587, 589, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_192 :
    m7hbbr_07bb_odBoxOk 2
      ⟨589, 591, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_193 :
    m7hbbr_07bb_odBoxOk 2
      ⟨591, 593, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_194 :
    m7hbbr_07bb_odBoxOk 2
      ⟨593, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_195 :
    m7hbbr_07bb_odBoxOk 2
      ⟨595, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_196 :
    m7hbbr_07bb_odBoxOk 2
      ⟨599, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_197 :
    m7hbbr_07bb_odBoxOk 2
      ⟨603, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_198 :
    m7hbbr_07bb_odBoxOk 2
      ⟨607, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_199 :
    m7hbbr_07bb_odBoxOk 2
      ⟨611, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_200 :
    m7hbbr_07bb_odBoxOk 2
      ⟨615, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_201 :
    m7hbbr_07bb_odBoxOk 2
      ⟨619, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_202 :
    m7hbbr_07bb_odBoxOk 2
      ⟨623, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_203 :
    m7hbbr_07bb_odBoxOk 2
      ⟨627, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_204 :
    m7hbbr_07bb_odBoxOk 2
      ⟨631, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_205 :
    m7hbbr_07bb_odBoxOk 2
      ⟨635, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_206 :
    m7hbbr_07bb_odBoxOk 2
      ⟨639, 643, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_207 :
    m7hbbr_07bb_odBoxOk 2
      ⟨643, 647, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_208 :
    m7hbbr_07bb_odBoxOk 2
      ⟨647, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_209 :
    m7hbbr_07bb_odBoxOk 2
      ⟨651, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_210 :
    m7hbbr_07bb_odBoxOk 2
      ⟨655, 659, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_211 :
    m7hbbr_07bb_odBoxOk 2
      ⟨659, 663, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_212 :
    m7hbbr_07bb_odBoxOk 2
      ⟨663, 667, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_213 :
    m7hbbr_07bb_odBoxOk 2
      ⟨667, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_214 :
    m7hbbr_07bb_odBoxOk 2
      ⟨671, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_215 :
    m7hbbr_07bb_odBoxOk 2
      ⟨675, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_216 :
    m7hbbr_07bb_odBoxOk 2
      ⟨679, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_217 :
    m7hbbr_07bb_odBoxOk 2
      ⟨683, 687, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_218 :
    m7hbbr_07bb_odBoxOk 2
      ⟨687, 691, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_219 :
    m7hbbr_07bb_odBoxOk 2
      ⟨691, 695, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_220 :
    m7hbbr_07bb_odBoxOk 2
      ⟨695, 699, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_221 :
    m7hbbr_07bb_odBoxOk 2
      ⟨699, 703, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_222 :
    m7hbbr_07bb_odBoxOk 2
      ⟨703, 707, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_223 :
    m7hbbr_07bb_odBoxOk 2
      ⟨707, 711, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_224 :
    m7hbbr_07bb_odBoxOk 2
      ⟨711, 715, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_225 :
    m7hbbr_07bb_odBoxOk 2
      ⟨715, 719, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_226 :
    m7hbbr_07bb_odBoxOk 2
      ⟨719, 723, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_227 :
    m7hbbr_07bb_odBoxOk 2
      ⟨723, 727, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_228 :
    m7hbbr_07bb_odBoxOk 2
      ⟨727, 731, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_229 :
    m7hbbr_07bb_odBoxOk 2
      ⟨731, 739, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_230 :
    m7hbbr_07bb_odBoxOk 2
      ⟨739, 747, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_231 :
    m7hbbr_07bb_odBoxOk 2
      ⟨747, 755, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_232 :
    m7hbbr_07bb_odBoxOk 2
      ⟨755, 763, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_233 :
    m7hbbr_07bb_odBoxOk 2
      ⟨763, 771, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_234 :
    m7hbbr_07bb_odBoxOk 2
      ⟨771, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_235 :
    m7hbbr_07bb_odBoxOk 2
      ⟨779, 787, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_236 :
    m7hbbr_07bb_odBoxOk 2
      ⟨787, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_237 :
    m7hbbr_07bb_odBoxOk 2
      ⟨795, 803, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_238 :
    m7hbbr_07bb_odBoxOk 2
      ⟨803, 811, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_239 :
    m7hbbr_07bb_odBoxOk 2
      ⟨811, 819, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_240 :
    m7hbbr_07bb_odBoxOk 2
      ⟨819, 827, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_241 :
    m7hbbr_07bb_odBoxOk 2
      ⟨827, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_242 :
    m7hbbr_07bb_odBoxOk 2
      ⟨835, 843, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_243 :
    m7hbbr_07bb_odBoxOk 2
      ⟨843, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_244 :
    m7hbbr_07bb_odBoxOk 2
      ⟨847, 851, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_245 :
    m7hbbr_07bb_odBoxOk 2
      ⟨851, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_246 :
    m7hbbr_07bb_odBoxOk 2
      ⟨855, 859, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_247 :
    m7hbbr_07bb_odBoxOk 2
      ⟨859, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_248 :
    m7hbbr_07bb_odBoxOk 2
      ⟨863, 867, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_249 :
    m7hbbr_07bb_odBoxOk 2
      ⟨867, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_250 :
    m7hbbr_07bb_odBoxOk 2
      ⟨871, 875, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_251 :
    m7hbbr_07bb_odBoxOk 2
      ⟨875, 879, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_252 :
    m7hbbr_07bb_odBoxOk 2
      ⟨879, 883, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_253 :
    m7hbbr_07bb_odBoxOk 2
      ⟨883, 887, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_254 :
    m7hbbr_07bb_odBoxOk 2
      ⟨887, 891, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_255 :
    m7hbbr_07bb_odBoxOk 2
      ⟨891, 895, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_256 :
    m7hbbr_07bb_odBoxOk 2
      ⟨895, 899, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_257 :
    m7hbbr_07bb_odBoxOk 2
      ⟨899, 903, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_258 :
    m7hbbr_07bb_odBoxOk 2
      ⟨903, 907, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_259 :
    m7hbbr_07bb_odBoxOk 2
      ⟨907, 911, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_260 :
    m7hbbr_07bb_odBoxOk 2
      ⟨911, 915, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_261 :
    m7hbbr_07bb_odBoxOk 2
      ⟨915, 919, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_262 :
    m7hbbr_07bb_odBoxOk 2
      ⟨919, 923, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_263 :
    m7hbbr_07bb_odBoxOk 2
      ⟨923, 927, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_264 :
    m7hbbr_07bb_odBoxOk 2
      ⟨927, 931, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_265 :
    m7hbbr_07bb_odBoxOk 2
      ⟨931, 935, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_266 :
    m7hbbr_07bb_odBoxOk 2
      ⟨935, 939, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_267 :
    m7hbbr_07bb_odBoxOk 2
      ⟨939, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_268 :
    m7hbbr_07bb_odBoxOk 2
      ⟨943, 947, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_269 :
    m7hbbr_07bb_odBoxOk 2
      ⟨947, 951, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_270 :
    m7hbbr_07bb_odBoxOk 2
      ⟨951, 955, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_271 :
    m7hbbr_07bb_odBoxOk 2
      ⟨955, 959, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_272 :
    m7hbbr_07bb_odBoxOk 2
      ⟨959, 967, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_273 :
    m7hbbr_07bb_odBoxOk 2
      ⟨967, 975, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_274 :
    m7hbbr_07bb_odBoxOk 2
      ⟨975, 983, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_275 :
    m7hbbr_07bb_odBoxOk 2
      ⟨983, 991, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_276 :
    m7hbbr_07bb_odBoxOk 2
      ⟨991, 999, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_277 :
    m7hbbr_07bb_odBoxOk 2
      ⟨999, 1007, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_278 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1007, 1015, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_279 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1015, 1023, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_280 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1023, 1031, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_281 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1031, 1039, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_282 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1039, 1047, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_283 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1047, 1055, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_284 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1055, 1063, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_285 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1063, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_286 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_287 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1079, 1087, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_288 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1087, 1095, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_289 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1095, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_290 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1103, 1119, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_291 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1119, 1135, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_292 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1135, 1151, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_293 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1151, 1167, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_294 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1167, 1183, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_295 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1183, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_296 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1199, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_297 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1215, 1231, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_298 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1231, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_299 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1247, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_300 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1263, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_301 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1279, 1295, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_302 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1295, 1311, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_303 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1311, 1327, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_304 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1327, 1343, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_305 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1343, 1375, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_306 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1375, 1407, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_307 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1407, 1439, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_308 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1439, 1471, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_309 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1471, 1503, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_310 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1503, 1535, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_311 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1535, 1567, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_312 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1567, 1599, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_313 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1599, 1631, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_314 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1631, 1663, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_315 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1663, 1695, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_316 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1695, 1727, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_317 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1727, 1759, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_318 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1759, 1791, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_319 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1791, 1855, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_320 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1855, 1919, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_321 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1919, 1983, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_322 :
    m7hbbr_07bb_odBoxOk 2
      ⟨1983, 2047, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_323 :
    m7hbbr_07bb_odBoxOk 2
      ⟨2047, 2111, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_324 :
    m7hbbr_07bb_odBoxOk 2
      ⟨2111, 2175, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_325 :
    m7hbbr_07bb_odBoxOk 2
      ⟨2175, 2239, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_326 :
    m7hbbr_07bb_odBoxOk 2
      ⟨2239, 2303, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_327 :
    m7hbbr_07bb_odBoxOk 2
      ⟨2303, 2367, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_328 :
    m7hbbr_07bb_odBoxOk 2
      ⟨2367, 2431, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_329 :
    m7hbbr_07bb_odBoxOk 2
      ⟨2431, 2495, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_330 :
    m7hbbr_07bb_odBoxOk 2
      ⟨2495, 2559, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_331 :
    m7hbbr_07bb_odBoxOk 2
      ⟨2559, 2623, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_332 :
    m7hbbr_07bb_odBoxOk 2
      ⟨2623, 2687, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_333 :
    m7hbbr_07bb_odBoxOk 2
      ⟨2687, 2815, 128, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_334 :
    m7hbbr_07bb_odBoxOk 2
      ⟨2815, 2943, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_335 :
    m7hbbr_07bb_odBoxOk 2
      ⟨2943, 3071, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_336 :
    m7hbbr_07bb_odBoxOk 2
      ⟨3071, 3199, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_337 :
    m7hbbr_07bb_odBoxOk 2
      ⟨3199, 3327, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_338 :
    m7hbbr_07bb_odBoxOk 2
      ⟨3327, 3455, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_339 :
    m7hbbr_07bb_odBoxOk 2
      ⟨3455, 3583, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_340 :
    m7hbbr_07bb_odBoxOk 2
      ⟨3583, 3711, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_341 :
    m7hbbr_07bb_odBoxOk 2
      ⟨3711, 3839, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_342 :
    m7hbbr_07bb_odBoxOk 2
      ⟨3839, 3967, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_343 :
    m7hbbr_07bb_odBoxOk 2
      ⟨3967, 4095, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_344 :
    m7hbbr_07bb_odBoxOk 2
      ⟨4095, 4223, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_345 :
    m7hbbr_07bb_odBoxOk 2
      ⟨4223, 4351, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_346 :
    m7hbbr_07bb_odBoxOk 2
      ⟨4351, 4479, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_347 :
    m7hbbr_07bb_odBoxOk 2
      ⟨4479, 4735, 128, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_348 :
    m7hbbr_07bb_odBoxOk 2
      ⟨4735, 4991, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_349 :
    m7hbbr_07bb_odBoxOk 2
      ⟨4991, 5247, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_350 :
    m7hbbr_07bb_odBoxOk 2
      ⟨5247, 5503, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_351 :
    m7hbbr_07bb_odBoxOk 2
      ⟨5503, 5759, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_352 :
    m7hbbr_07bb_odBoxOk 2
      ⟨11518, 11903, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_353 :
    m7hbbr_07bb_odBoxOk 2
      ⟨11903, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 2
      48 1
      947 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 2
      48 1
      3 1 (m7hbbr_07bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_59 <|
  hr
private theorem m7hbbr_07bb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 2
      48 1
      1007 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 2
      48 1
      947 256 (m7hbbr_07bb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_119 <|
  hr
private theorem m7hbbr_07bb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 2
      48 1
      565 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 2
      48 1
      1007 256 (m7hbbr_07bb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_179 <|
  hr
private theorem m7hbbr_07bb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 2
      48 1
      819 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 2
      48 1
      565 128 (m7hbbr_07bb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_239 <|
  hr
private theorem m7hbbr_07bb_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 2
      48 1
      1263 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 2
      48 1
      819 128 (m7hbbr_07bb_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_299 <|
  hr
private theorem m7hbbr_07bb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 2
      48 1
      1263 128 m7hbbr_07bb_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od2_353 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_07bb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 2
      48 1
      3 1 m7hbbr_07bb_od2_boxes = true :=
  m7hbbr_07bb_od2_ok_s0 <|
  m7hbbr_07bb_od2_ok_s1 <|
  m7hbbr_07bb_od2_ok_s2 <|
  m7hbbr_07bb_od2_ok_s3 <|
  m7hbbr_07bb_od2_ok_s4 <|
  m7hbbr_07bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
