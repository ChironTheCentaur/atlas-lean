/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00aaaCore

/-!
# Mixed Odd Chunk 8 for `[0.517,0.517044]x[1.399,1.399063]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6tm_00aaa` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6tm_00aaa_od8_0 :
    b6tm_00aaa_odBoxOk 8
      ⟨288, 289, 32, 51, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_1 :
    b6tm_00aaa_odBoxOk 8
      ⟨289, 290, 32, 51, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_2 :
    b6tm_00aaa_odBoxOk 8
      ⟨580, 581, 64, 51, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_3 :
    b6tm_00aaa_odBoxOk 8
      ⟨581, 582, 64, 51, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_4 :
    b6tm_00aaa_odBoxOk 8
      ⟨582, 583, 64, 51, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_5 :
    b6tm_00aaa_odBoxOk 8
      ⟨583, 584, 64, 51, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_6 :
    b6tm_00aaa_odBoxOk 8
      ⟨584, 585, 64, 51, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_7 :
    b6tm_00aaa_odBoxOk 8
      ⟨585, 586, 64, 51, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_8 :
    b6tm_00aaa_odBoxOk 8
      ⟨586, 587, 64, 51, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_9 :
    b6tm_00aaa_odBoxOk 8
      ⟨587, 588, 64, 51, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_10 :
    b6tm_00aaa_odBoxOk 8
      ⟨588, 589, 64, 51, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_11 :
    b6tm_00aaa_odBoxOk 8
      ⟨589, 590, 64, 51, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_12 :
    b6tm_00aaa_odBoxOk 8
      ⟨590, 591, 64, 51, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_13 :
    b6tm_00aaa_odBoxOk 8
      ⟨1182, 1183, 128, 51, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_14 :
    b6tm_00aaa_odBoxOk 8
      ⟨1183, 1184, 128, 51, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_15 :
    b6tm_00aaa_odBoxOk 8
      ⟨1184, 1185, 128, 51, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_16 :
    b6tm_00aaa_odBoxOk 8
      ⟨1185, 1186, 128, 51, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_17 :
    b6tm_00aaa_odBoxOk 8
      ⟨1186, 1187, 128, 51, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_18 :
    b6tm_00aaa_odBoxOk 8
      ⟨1187, 1188, 128, 51, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_19 :
    b6tm_00aaa_odBoxOk 8
      ⟨1188, 1189, 128, 51, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_20 :
    b6tm_00aaa_odBoxOk 8
      ⟨1189, 1190, 128, 51, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_21 :
    b6tm_00aaa_odBoxOk 8
      ⟨1190, 1191, 128, 51, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_22 :
    b6tm_00aaa_odBoxOk 8
      ⟨1191, 1192, 128, 51, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_23 :
    b6tm_00aaa_odBoxOk 8
      ⟨1192, 1193, 128, 51, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_24 :
    b6tm_00aaa_odBoxOk 8
      ⟨1193, 1194, 128, 51, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_25 :
    b6tm_00aaa_odBoxOk 8
      ⟨1194, 1195, 128, 51, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_26 :
    b6tm_00aaa_odBoxOk 8
      ⟨1195, 1196, 128, 51, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_27 :
    b6tm_00aaa_odBoxOk 8
      ⟨1196, 1197, 128, 51, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_28 :
    b6tm_00aaa_odBoxOk 8
      ⟨1197, 1198, 128, 51, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_29 :
    b6tm_00aaa_odBoxOk 8
      ⟨1198, 1199, 128, 51, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_30 :
    b6tm_00aaa_odBoxOk 8
      ⟨1199, 1200, 128, 51, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_31 :
    b6tm_00aaa_odBoxOk 8
      ⟨1200, 1201, 128, 51, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_32 :
    b6tm_00aaa_odBoxOk 8
      ⟨1201, 1202, 128, 51, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_33 :
    b6tm_00aaa_odBoxOk 8
      ⟨2404, 2405, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_34 :
    b6tm_00aaa_odBoxOk 8
      ⟨2405, 2406, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_35 :
    b6tm_00aaa_odBoxOk 8
      ⟨2406, 2407, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_36 :
    b6tm_00aaa_odBoxOk 8
      ⟨2407, 2408, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_37 :
    b6tm_00aaa_odBoxOk 8
      ⟨2408, 2409, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_38 :
    b6tm_00aaa_odBoxOk 8
      ⟨2409, 2410, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_39 :
    b6tm_00aaa_odBoxOk 8
      ⟨2410, 2411, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_40 :
    b6tm_00aaa_odBoxOk 8
      ⟨2411, 2412, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_41 :
    b6tm_00aaa_odBoxOk 8
      ⟨2412, 2413, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_42 :
    b6tm_00aaa_odBoxOk 8
      ⟨2413, 2414, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_43 :
    b6tm_00aaa_odBoxOk 8
      ⟨2414, 2415, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_44 :
    b6tm_00aaa_odBoxOk 8
      ⟨2415, 2416, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_45 :
    b6tm_00aaa_odBoxOk 8
      ⟨2416, 2417, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_46 :
    b6tm_00aaa_odBoxOk 8
      ⟨2417, 2418, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_47 :
    b6tm_00aaa_odBoxOk 8
      ⟨2418, 2419, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_48 :
    b6tm_00aaa_odBoxOk 8
      ⟨2419, 2420, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_49 :
    b6tm_00aaa_odBoxOk 8
      ⟨2420, 2421, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_50 :
    b6tm_00aaa_odBoxOk 8
      ⟨2421, 2422, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_51 :
    b6tm_00aaa_odBoxOk 8
      ⟨2422, 2423, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_52 :
    b6tm_00aaa_odBoxOk 8
      ⟨2423, 2424, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_53 :
    b6tm_00aaa_odBoxOk 8
      ⟨2424, 2425, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_54 :
    b6tm_00aaa_odBoxOk 8
      ⟨2425, 2426, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_55 :
    b6tm_00aaa_odBoxOk 8
      ⟨2426, 2427, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_56 :
    b6tm_00aaa_odBoxOk 8
      ⟨2427, 2428, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_57 :
    b6tm_00aaa_odBoxOk 8
      ⟨2428, 2429, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_58 :
    b6tm_00aaa_odBoxOk 8
      ⟨2429, 2430, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_59 :
    b6tm_00aaa_odBoxOk 8
      ⟨2430, 2431, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_60 :
    b6tm_00aaa_odBoxOk 8
      ⟨2431, 2432, 256, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_61 :
    b6tm_00aaa_odBoxOk 8
      ⟨2432, 2433, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_62 :
    b6tm_00aaa_odBoxOk 8
      ⟨2433, 2434, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_63 :
    b6tm_00aaa_odBoxOk 8
      ⟨2434, 2435, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_64 :
    b6tm_00aaa_odBoxOk 8
      ⟨2435, 2436, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_65 :
    b6tm_00aaa_odBoxOk 8
      ⟨2436, 2437, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_66 :
    b6tm_00aaa_odBoxOk 8
      ⟨2437, 2438, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_67 :
    b6tm_00aaa_odBoxOk 8
      ⟨2438, 2439, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_68 :
    b6tm_00aaa_odBoxOk 8
      ⟨2439, 2440, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_69 :
    b6tm_00aaa_odBoxOk 8
      ⟨2440, 2441, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_70 :
    b6tm_00aaa_odBoxOk 8
      ⟨2441, 2442, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_71 :
    b6tm_00aaa_odBoxOk 8
      ⟨2442, 2443, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_72 :
    b6tm_00aaa_odBoxOk 8
      ⟨2443, 2444, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_73 :
    b6tm_00aaa_odBoxOk 8
      ⟨2444, 2445, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_74 :
    b6tm_00aaa_odBoxOk 8
      ⟨2445, 2446, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_75 :
    b6tm_00aaa_odBoxOk 8
      ⟨2446, 2447, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_76 :
    b6tm_00aaa_odBoxOk 8
      ⟨2447, 2448, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_77 :
    b6tm_00aaa_odBoxOk 8
      ⟨2448, 2449, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_78 :
    b6tm_00aaa_odBoxOk 8
      ⟨2449, 2450, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_79 :
    b6tm_00aaa_odBoxOk 8
      ⟨2450, 2451, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_80 :
    b6tm_00aaa_odBoxOk 8
      ⟨2451, 2452, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_81 :
    b6tm_00aaa_odBoxOk 8
      ⟨2452, 2453, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_82 :
    b6tm_00aaa_odBoxOk 8
      ⟨2453, 2454, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_83 :
    b6tm_00aaa_odBoxOk 8
      ⟨2454, 2455, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_84 :
    b6tm_00aaa_odBoxOk 8
      ⟨2455, 2456, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_85 :
    b6tm_00aaa_odBoxOk 8
      ⟨2456, 2457, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_86 :
    b6tm_00aaa_odBoxOk 8
      ⟨2457, 2458, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_87 :
    b6tm_00aaa_odBoxOk 8
      ⟨2458, 2459, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_88 :
    b6tm_00aaa_odBoxOk 8
      ⟨2459, 2460, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_89 :
    b6tm_00aaa_odBoxOk 8
      ⟨2460, 2461, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_90 :
    b6tm_00aaa_odBoxOk 8
      ⟨2461, 2462, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_91 :
    b6tm_00aaa_odBoxOk 8
      ⟨2462, 2463, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_92 :
    b6tm_00aaa_odBoxOk 8
      ⟨2463, 2464, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_93 :
    b6tm_00aaa_odBoxOk 8
      ⟨2464, 2465, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_94 :
    b6tm_00aaa_odBoxOk 8
      ⟨2465, 2466, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_95 :
    b6tm_00aaa_odBoxOk 8
      ⟨1233, 1234, 128, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_96 :
    b6tm_00aaa_odBoxOk 8
      ⟨1234, 1235, 128, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_97 :
    b6tm_00aaa_odBoxOk 8
      ⟨1235, 1236, 128, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_98 :
    b6tm_00aaa_odBoxOk 8
      ⟨1236, 1237, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_99 :
    b6tm_00aaa_odBoxOk 8
      ⟨1237, 1238, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_100 :
    b6tm_00aaa_odBoxOk 8
      ⟨1238, 1239, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_101 :
    b6tm_00aaa_odBoxOk 8
      ⟨1239, 1240, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_102 :
    b6tm_00aaa_odBoxOk 8
      ⟨1240, 1241, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_103 :
    b6tm_00aaa_odBoxOk 8
      ⟨1241, 1242, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_104 :
    b6tm_00aaa_odBoxOk 8
      ⟨1242, 1243, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_105 :
    b6tm_00aaa_odBoxOk 8
      ⟨1243, 1244, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_106 :
    b6tm_00aaa_odBoxOk 8
      ⟨1244, 1245, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_107 :
    b6tm_00aaa_odBoxOk 8
      ⟨1245, 1246, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_108 :
    b6tm_00aaa_odBoxOk 8
      ⟨1246, 1247, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_109 :
    b6tm_00aaa_odBoxOk 8
      ⟨1247, 1248, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_110 :
    b6tm_00aaa_odBoxOk 8
      ⟨1248, 1249, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_111 :
    b6tm_00aaa_odBoxOk 8
      ⟨1249, 1250, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_112 :
    b6tm_00aaa_odBoxOk 8
      ⟨1250, 1251, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_113 :
    b6tm_00aaa_odBoxOk 8
      ⟨1251, 1252, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_114 :
    b6tm_00aaa_odBoxOk 8
      ⟨1252, 1253, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_115 :
    b6tm_00aaa_odBoxOk 8
      ⟨1253, 1254, 128, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_116 :
    b6tm_00aaa_odBoxOk 8
      ⟨1254, 1255, 128, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_117 :
    b6tm_00aaa_odBoxOk 8
      ⟨1255, 1256, 128, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_118 :
    b6tm_00aaa_odBoxOk 8
      ⟨2512, 2513, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_119 :
    b6tm_00aaa_odBoxOk 8
      ⟨2513, 2514, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_120 :
    b6tm_00aaa_odBoxOk 8
      ⟨2514, 2515, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_121 :
    b6tm_00aaa_odBoxOk 8
      ⟨2515, 2516, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_122 :
    b6tm_00aaa_odBoxOk 8
      ⟨2516, 2517, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_123 :
    b6tm_00aaa_odBoxOk 8
      ⟨2517, 2518, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_124 :
    b6tm_00aaa_odBoxOk 8
      ⟨2518, 2519, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_125 :
    b6tm_00aaa_odBoxOk 8
      ⟨2519, 2520, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_126 :
    b6tm_00aaa_odBoxOk 8
      ⟨2520, 2521, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_127 :
    b6tm_00aaa_odBoxOk 8
      ⟨2521, 2522, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_128 :
    b6tm_00aaa_odBoxOk 8
      ⟨2522, 2523, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_129 :
    b6tm_00aaa_odBoxOk 8
      ⟨2523, 2524, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_130 :
    b6tm_00aaa_odBoxOk 8
      ⟨2524, 2525, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_131 :
    b6tm_00aaa_odBoxOk 8
      ⟨2525, 2526, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_132 :
    b6tm_00aaa_odBoxOk 8
      ⟨2526, 2527, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_133 :
    b6tm_00aaa_odBoxOk 8
      ⟨2527, 2528, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_134 :
    b6tm_00aaa_odBoxOk 8
      ⟨2528, 2529, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_135 :
    b6tm_00aaa_odBoxOk 8
      ⟨2529, 2530, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_136 :
    b6tm_00aaa_odBoxOk 8
      ⟨2530, 2531, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_137 :
    b6tm_00aaa_odBoxOk 8
      ⟨2531, 2532, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_138 :
    b6tm_00aaa_odBoxOk 8
      ⟨2532, 2533, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_139 :
    b6tm_00aaa_odBoxOk 8
      ⟨2533, 2534, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_140 :
    b6tm_00aaa_odBoxOk 8
      ⟨2534, 2535, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_141 :
    b6tm_00aaa_odBoxOk 8
      ⟨2535, 2536, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_142 :
    b6tm_00aaa_odBoxOk 8
      ⟨2536, 2537, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_143 :
    b6tm_00aaa_odBoxOk 8
      ⟨2537, 2538, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_144 :
    b6tm_00aaa_odBoxOk 8
      ⟨2538, 2539, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_145 :
    b6tm_00aaa_odBoxOk 8
      ⟨2539, 2540, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_146 :
    b6tm_00aaa_odBoxOk 8
      ⟨2540, 2541, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_147 :
    b6tm_00aaa_odBoxOk 8
      ⟨2541, 2542, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_148 :
    b6tm_00aaa_odBoxOk 8
      ⟨2542, 2543, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_149 :
    b6tm_00aaa_odBoxOk 8
      ⟨2543, 2544, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_150 :
    b6tm_00aaa_odBoxOk 8
      ⟨2544, 2545, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_151 :
    b6tm_00aaa_odBoxOk 8
      ⟨2545, 2546, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_152 :
    b6tm_00aaa_odBoxOk 8
      ⟨2546, 2547, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_153 :
    b6tm_00aaa_odBoxOk 8
      ⟨2547, 2548, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_154 :
    b6tm_00aaa_odBoxOk 8
      ⟨2548, 2549, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_155 :
    b6tm_00aaa_odBoxOk 8
      ⟨2549, 2550, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_156 :
    b6tm_00aaa_odBoxOk 8
      ⟨2550, 2551, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_157 :
    b6tm_00aaa_odBoxOk 8
      ⟨2551, 2552, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_158 :
    b6tm_00aaa_odBoxOk 8
      ⟨2552, 2553, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_159 :
    b6tm_00aaa_odBoxOk 8
      ⟨2553, 2554, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_160 :
    b6tm_00aaa_odBoxOk 8
      ⟨2554, 2555, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_161 :
    b6tm_00aaa_odBoxOk 8
      ⟨2555, 2556, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_162 :
    b6tm_00aaa_odBoxOk 8
      ⟨2556, 2557, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_163 :
    b6tm_00aaa_odBoxOk 8
      ⟨2557, 2558, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_164 :
    b6tm_00aaa_odBoxOk 8
      ⟨2558, 2559, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_165 :
    b6tm_00aaa_odBoxOk 8
      ⟨2559, 2560, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_166 :
    b6tm_00aaa_odBoxOk 8
      ⟨2560, 2561, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_167 :
    b6tm_00aaa_odBoxOk 8
      ⟨2561, 2562, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_168 :
    b6tm_00aaa_odBoxOk 8
      ⟨2562, 2563, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_169 :
    b6tm_00aaa_odBoxOk 8
      ⟨2563, 2564, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_170 :
    b6tm_00aaa_odBoxOk 8
      ⟨2564, 2565, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_171 :
    b6tm_00aaa_odBoxOk 8
      ⟨2565, 2566, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_172 :
    b6tm_00aaa_odBoxOk 8
      ⟨2566, 2567, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_173 :
    b6tm_00aaa_odBoxOk 8
      ⟨2567, 2568, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_174 :
    b6tm_00aaa_odBoxOk 8
      ⟨2568, 2569, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_175 :
    b6tm_00aaa_odBoxOk 8
      ⟨2569, 2570, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_176 :
    b6tm_00aaa_odBoxOk 8
      ⟨2570, 2571, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_177 :
    b6tm_00aaa_odBoxOk 8
      ⟨2571, 2572, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_178 :
    b6tm_00aaa_odBoxOk 8
      ⟨2572, 2573, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_179 :
    b6tm_00aaa_odBoxOk 8
      ⟨2573, 2574, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_180 :
    b6tm_00aaa_odBoxOk 8
      ⟨2574, 2575, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_181 :
    b6tm_00aaa_odBoxOk 8
      ⟨2575, 2576, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_182 :
    b6tm_00aaa_odBoxOk 8
      ⟨2576, 2577, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_183 :
    b6tm_00aaa_odBoxOk 8
      ⟨2577, 2578, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_184 :
    b6tm_00aaa_odBoxOk 8
      ⟨2578, 2579, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_185 :
    b6tm_00aaa_odBoxOk 8
      ⟨2579, 2580, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_186 :
    b6tm_00aaa_odBoxOk 8
      ⟨2580, 2581, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_187 :
    b6tm_00aaa_odBoxOk 8
      ⟨2581, 2582, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_188 :
    b6tm_00aaa_odBoxOk 8
      ⟨2582, 2583, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_189 :
    b6tm_00aaa_odBoxOk 8
      ⟨2583, 2584, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_190 :
    b6tm_00aaa_odBoxOk 8
      ⟨2584, 2585, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_191 :
    b6tm_00aaa_odBoxOk 8
      ⟨2585, 2586, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_192 :
    b6tm_00aaa_odBoxOk 8
      ⟨2586, 2587, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_193 :
    b6tm_00aaa_odBoxOk 8
      ⟨2587, 2588, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_194 :
    b6tm_00aaa_odBoxOk 8
      ⟨2588, 2589, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_195 :
    b6tm_00aaa_odBoxOk 8
      ⟨2589, 2590, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_196 :
    b6tm_00aaa_odBoxOk 8
      ⟨2590, 2591, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_197 :
    b6tm_00aaa_odBoxOk 8
      ⟨2591, 2592, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_198 :
    b6tm_00aaa_odBoxOk 8
      ⟨2592, 2593, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_199 :
    b6tm_00aaa_odBoxOk 8
      ⟨2593, 2594, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_200 :
    b6tm_00aaa_odBoxOk 8
      ⟨2594, 2595, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_201 :
    b6tm_00aaa_odBoxOk 8
      ⟨2595, 2596, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_202 :
    b6tm_00aaa_odBoxOk 8
      ⟨2596, 2597, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_203 :
    b6tm_00aaa_odBoxOk 8
      ⟨2597, 2598, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_204 :
    b6tm_00aaa_odBoxOk 8
      ⟨2598, 2599, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_205 :
    b6tm_00aaa_odBoxOk 8
      ⟨2599, 2600, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_206 :
    b6tm_00aaa_odBoxOk 8
      ⟨2600, 2601, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_207 :
    b6tm_00aaa_odBoxOk 8
      ⟨2601, 2602, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_208 :
    b6tm_00aaa_odBoxOk 8
      ⟨2602, 2603, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_209 :
    b6tm_00aaa_odBoxOk 8
      ⟨2603, 2604, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_210 :
    b6tm_00aaa_odBoxOk 8
      ⟨2604, 2605, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_211 :
    b6tm_00aaa_odBoxOk 8
      ⟨2605, 2606, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_212 :
    b6tm_00aaa_odBoxOk 8
      ⟨2606, 2607, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_213 :
    b6tm_00aaa_odBoxOk 8
      ⟨2607, 2608, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_214 :
    b6tm_00aaa_odBoxOk 8
      ⟨2608, 2609, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_215 :
    b6tm_00aaa_odBoxOk 8
      ⟨2609, 2610, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_216 :
    b6tm_00aaa_odBoxOk 8
      ⟨2610, 2611, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_217 :
    b6tm_00aaa_odBoxOk 8
      ⟨2611, 2612, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_218 :
    b6tm_00aaa_odBoxOk 8
      ⟨2612, 2613, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_219 :
    b6tm_00aaa_odBoxOk 8
      ⟨2613, 2614, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_220 :
    b6tm_00aaa_odBoxOk 8
      ⟨2614, 2615, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_221 :
    b6tm_00aaa_odBoxOk 8
      ⟨2615, 2616, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_222 :
    b6tm_00aaa_odBoxOk 8
      ⟨2616, 2617, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_223 :
    b6tm_00aaa_odBoxOk 8
      ⟨2617, 2618, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_224 :
    b6tm_00aaa_odBoxOk 8
      ⟨2618, 2619, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_225 :
    b6tm_00aaa_odBoxOk 8
      ⟨2619, 2620, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_226 :
    b6tm_00aaa_odBoxOk 8
      ⟨2620, 2621, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_227 :
    b6tm_00aaa_odBoxOk 8
      ⟨2621, 2622, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_228 :
    b6tm_00aaa_odBoxOk 8
      ⟨2622, 2623, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_229 :
    b6tm_00aaa_odBoxOk 8
      ⟨2623, 2624, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_230 :
    b6tm_00aaa_odBoxOk 8
      ⟨2624, 2625, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_231 :
    b6tm_00aaa_odBoxOk 8
      ⟨2625, 2626, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_232 :
    b6tm_00aaa_odBoxOk 8
      ⟨2626, 2627, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_233 :
    b6tm_00aaa_odBoxOk 8
      ⟨2627, 2628, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_234 :
    b6tm_00aaa_odBoxOk 8
      ⟨2628, 2629, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_235 :
    b6tm_00aaa_odBoxOk 8
      ⟨2629, 2630, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_236 :
    b6tm_00aaa_odBoxOk 8
      ⟨2630, 2631, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_237 :
    b6tm_00aaa_odBoxOk 8
      ⟨2631, 2632, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_238 :
    b6tm_00aaa_odBoxOk 8
      ⟨1316, 1317, 128, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_239 :
    b6tm_00aaa_odBoxOk 8
      ⟨1317, 1318, 128, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_240 :
    b6tm_00aaa_odBoxOk 8
      ⟨1318, 1319, 128, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_241 :
    b6tm_00aaa_odBoxOk 8
      ⟨1319, 1320, 128, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_242 :
    b6tm_00aaa_odBoxOk 8
      ⟨1320, 1321, 128, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_243 :
    b6tm_00aaa_odBoxOk 8
      ⟨1321, 1322, 128, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_244 :
    b6tm_00aaa_odBoxOk 8
      ⟨1322, 1323, 128, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_245 :
    b6tm_00aaa_odBoxOk 8
      ⟨1323, 1324, 128, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_246 :
    b6tm_00aaa_odBoxOk 8
      ⟨1324, 1325, 128, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_247 :
    b6tm_00aaa_odBoxOk 8
      ⟨1325, 1326, 128, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_248 :
    b6tm_00aaa_odBoxOk 8
      ⟨1326, 1327, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_249 :
    b6tm_00aaa_odBoxOk 8
      ⟨1327, 1328, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_250 :
    b6tm_00aaa_odBoxOk 8
      ⟨1328, 1329, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_251 :
    b6tm_00aaa_odBoxOk 8
      ⟨1329, 1330, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_252 :
    b6tm_00aaa_odBoxOk 8
      ⟨1330, 1331, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_253 :
    b6tm_00aaa_odBoxOk 8
      ⟨1331, 1332, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_254 :
    b6tm_00aaa_odBoxOk 8
      ⟨1332, 1333, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_255 :
    b6tm_00aaa_odBoxOk 8
      ⟨1333, 1334, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_256 :
    b6tm_00aaa_odBoxOk 8
      ⟨1334, 1335, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_257 :
    b6tm_00aaa_odBoxOk 8
      ⟨1335, 1336, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_258 :
    b6tm_00aaa_odBoxOk 8
      ⟨1336, 1337, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_259 :
    b6tm_00aaa_odBoxOk 8
      ⟨1337, 1338, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_260 :
    b6tm_00aaa_odBoxOk 8
      ⟨1338, 1339, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_261 :
    b6tm_00aaa_odBoxOk 8
      ⟨1339, 1340, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_262 :
    b6tm_00aaa_odBoxOk 8
      ⟨1340, 1341, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_263 :
    b6tm_00aaa_odBoxOk 8
      ⟨1341, 1342, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_264 :
    b6tm_00aaa_odBoxOk 8
      ⟨1342, 1343, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_265 :
    b6tm_00aaa_odBoxOk 8
      ⟨1343, 1344, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_266 :
    b6tm_00aaa_odBoxOk 8
      ⟨1344, 1345, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_267 :
    b6tm_00aaa_odBoxOk 8
      ⟨1345, 1346, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_268 :
    b6tm_00aaa_odBoxOk 8
      ⟨1346, 1347, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_269 :
    b6tm_00aaa_odBoxOk 8
      ⟨1347, 1348, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_270 :
    b6tm_00aaa_odBoxOk 8
      ⟨1348, 1349, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_271 :
    b6tm_00aaa_odBoxOk 8
      ⟨1349, 1350, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_272 :
    b6tm_00aaa_odBoxOk 8
      ⟨1350, 1351, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_273 :
    b6tm_00aaa_odBoxOk 8
      ⟨1351, 1352, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_274 :
    b6tm_00aaa_odBoxOk 8
      ⟨1352, 1353, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_275 :
    b6tm_00aaa_odBoxOk 8
      ⟨1353, 1354, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_276 :
    b6tm_00aaa_odBoxOk 8
      ⟨1354, 1355, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_277 :
    b6tm_00aaa_odBoxOk 8
      ⟨1355, 1356, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_278 :
    b6tm_00aaa_odBoxOk 8
      ⟨1356, 1357, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_279 :
    b6tm_00aaa_odBoxOk 8
      ⟨1357, 1358, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_280 :
    b6tm_00aaa_odBoxOk 8
      ⟨679, 680, 64, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_281 :
    b6tm_00aaa_odBoxOk 8
      ⟨680, 681, 64, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_282 :
    b6tm_00aaa_odBoxOk 8
      ⟨681, 682, 64, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_283 :
    b6tm_00aaa_odBoxOk 8
      ⟨682, 683, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_284 :
    b6tm_00aaa_odBoxOk 8
      ⟨683, 684, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_285 :
    b6tm_00aaa_odBoxOk 8
      ⟨684, 685, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_286 :
    b6tm_00aaa_odBoxOk 8
      ⟨685, 686, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_287 :
    b6tm_00aaa_odBoxOk 8
      ⟨686, 687, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_288 :
    b6tm_00aaa_odBoxOk 8
      ⟨687, 688, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_289 :
    b6tm_00aaa_odBoxOk 8
      ⟨688, 689, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_290 :
    b6tm_00aaa_odBoxOk 8
      ⟨689, 690, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_291 :
    b6tm_00aaa_odBoxOk 8
      ⟨690, 691, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_292 :
    b6tm_00aaa_odBoxOk 8
      ⟨691, 692, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_293 :
    b6tm_00aaa_odBoxOk 8
      ⟨692, 693, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_294 :
    b6tm_00aaa_odBoxOk 8
      ⟨693, 694, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_295 :
    b6tm_00aaa_odBoxOk 8
      ⟨694, 695, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_296 :
    b6tm_00aaa_odBoxOk 8
      ⟨695, 696, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_297 :
    b6tm_00aaa_odBoxOk 8
      ⟨696, 697, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_298 :
    b6tm_00aaa_odBoxOk 8
      ⟨697, 698, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_299 :
    b6tm_00aaa_odBoxOk 8
      ⟨698, 699, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_300 :
    b6tm_00aaa_odBoxOk 8
      ⟨699, 700, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_301 :
    b6tm_00aaa_odBoxOk 8
      ⟨700, 701, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_302 :
    b6tm_00aaa_odBoxOk 8
      ⟨701, 702, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_303 :
    b6tm_00aaa_odBoxOk 8
      ⟨702, 703, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_304 :
    b6tm_00aaa_odBoxOk 8
      ⟨703, 704, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_305 :
    b6tm_00aaa_odBoxOk 8
      ⟨704, 705, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_306 :
    b6tm_00aaa_odBoxOk 8
      ⟨705, 706, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_307 :
    b6tm_00aaa_odBoxOk 8
      ⟨706, 707, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_308 :
    b6tm_00aaa_odBoxOk 8
      ⟨707, 708, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_309 :
    b6tm_00aaa_odBoxOk 8
      ⟨708, 709, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_310 :
    b6tm_00aaa_odBoxOk 8
      ⟨709, 710, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_311 :
    b6tm_00aaa_odBoxOk 8
      ⟨710, 711, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_312 :
    b6tm_00aaa_odBoxOk 8
      ⟨711, 712, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_313 :
    b6tm_00aaa_odBoxOk 8
      ⟨712, 713, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_314 :
    b6tm_00aaa_odBoxOk 8
      ⟨713, 714, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_315 :
    b6tm_00aaa_odBoxOk 8
      ⟨714, 715, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_316 :
    b6tm_00aaa_odBoxOk 8
      ⟨715, 716, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_317 :
    b6tm_00aaa_odBoxOk 8
      ⟨716, 717, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_318 :
    b6tm_00aaa_odBoxOk 8
      ⟨717, 718, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_319 :
    b6tm_00aaa_odBoxOk 8
      ⟨718, 719, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_320 :
    b6tm_00aaa_odBoxOk 8
      ⟨719, 720, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_321 :
    b6tm_00aaa_odBoxOk 8
      ⟨720, 721, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_322 :
    b6tm_00aaa_odBoxOk 8
      ⟨721, 722, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_323 :
    b6tm_00aaa_odBoxOk 8
      ⟨722, 723, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_324 :
    b6tm_00aaa_odBoxOk 8
      ⟨723, 724, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_325 :
    b6tm_00aaa_odBoxOk 8
      ⟨724, 725, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_326 :
    b6tm_00aaa_odBoxOk 8
      ⟨725, 726, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_327 :
    b6tm_00aaa_odBoxOk 8
      ⟨726, 727, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_328 :
    b6tm_00aaa_odBoxOk 8
      ⟨727, 728, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_329 :
    b6tm_00aaa_odBoxOk 8
      ⟨364, 365, 32, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_330 :
    b6tm_00aaa_odBoxOk 8
      ⟨365, 366, 32, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_331 :
    b6tm_00aaa_odBoxOk 8
      ⟨366, 367, 32, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_332 :
    b6tm_00aaa_odBoxOk 8
      ⟨367, 368, 32, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_333 :
    b6tm_00aaa_odBoxOk 8
      ⟨368, 369, 32, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_334 :
    b6tm_00aaa_odBoxOk 8
      ⟨369, 370, 32, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_335 :
    b6tm_00aaa_odBoxOk 8
      ⟨370, 371, 32, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_336 :
    b6tm_00aaa_odBoxOk 8
      ⟨371, 372, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_337 :
    b6tm_00aaa_odBoxOk 8
      ⟨372, 373, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_338 :
    b6tm_00aaa_odBoxOk 8
      ⟨373, 374, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_339 :
    b6tm_00aaa_odBoxOk 8
      ⟨374, 375, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_340 :
    b6tm_00aaa_odBoxOk 8
      ⟨375, 376, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_341 :
    b6tm_00aaa_odBoxOk 8
      ⟨376, 377, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_342 :
    b6tm_00aaa_odBoxOk 8
      ⟨377, 378, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_343 :
    b6tm_00aaa_odBoxOk 8
      ⟨378, 379, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_344 :
    b6tm_00aaa_odBoxOk 8
      ⟨379, 380, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_345 :
    b6tm_00aaa_odBoxOk 8
      ⟨380, 381, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_346 :
    b6tm_00aaa_odBoxOk 8
      ⟨381, 382, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_347 :
    b6tm_00aaa_odBoxOk 8
      ⟨382, 383, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_348 :
    b6tm_00aaa_odBoxOk 8
      ⟨383, 384, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_349 :
    b6tm_00aaa_odBoxOk 8
      ⟨384, 385, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_350 :
    b6tm_00aaa_odBoxOk 8
      ⟨385, 386, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_351 :
    b6tm_00aaa_odBoxOk 8
      ⟨386, 387, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_352 :
    b6tm_00aaa_odBoxOk 8
      ⟨387, 388, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_353 :
    b6tm_00aaa_odBoxOk 8
      ⟨388, 389, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_354 :
    b6tm_00aaa_odBoxOk 8
      ⟨389, 390, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_355 :
    b6tm_00aaa_odBoxOk 8
      ⟨390, 391, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_356 :
    b6tm_00aaa_odBoxOk 8
      ⟨391, 392, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_357 :
    b6tm_00aaa_odBoxOk 8
      ⟨392, 393, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_358 :
    b6tm_00aaa_odBoxOk 8
      ⟨393, 394, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_359 :
    b6tm_00aaa_odBoxOk 8
      ⟨394, 395, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_360 :
    b6tm_00aaa_odBoxOk 8
      ⟨395, 396, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_361 :
    b6tm_00aaa_odBoxOk 8
      ⟨396, 397, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_362 :
    b6tm_00aaa_odBoxOk 8
      ⟨397, 398, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_363 :
    b6tm_00aaa_odBoxOk 8
      ⟨398, 399, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_364 :
    b6tm_00aaa_odBoxOk 8
      ⟨399, 400, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_365 :
    b6tm_00aaa_odBoxOk 8
      ⟨400, 401, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_366 :
    b6tm_00aaa_odBoxOk 8
      ⟨401, 402, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_367 :
    b6tm_00aaa_odBoxOk 8
      ⟨402, 403, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_368 :
    b6tm_00aaa_odBoxOk 8
      ⟨403, 404, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_369 :
    b6tm_00aaa_odBoxOk 8
      ⟨404, 405, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_370 :
    b6tm_00aaa_odBoxOk 8
      ⟨405, 406, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_371 :
    b6tm_00aaa_odBoxOk 8
      ⟨406, 407, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_372 :
    b6tm_00aaa_odBoxOk 8
      ⟨407, 408, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_373 :
    b6tm_00aaa_odBoxOk 8
      ⟨408, 409, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_374 :
    b6tm_00aaa_odBoxOk 8
      ⟨409, 410, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_375 :
    b6tm_00aaa_odBoxOk 8
      ⟨410, 411, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_376 :
    b6tm_00aaa_odBoxOk 8
      ⟨411, 412, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_377 :
    b6tm_00aaa_odBoxOk 8
      ⟨412, 413, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_378 :
    b6tm_00aaa_odBoxOk 8
      ⟨413, 414, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_379 :
    b6tm_00aaa_odBoxOk 8
      ⟨414, 415, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_380 :
    b6tm_00aaa_odBoxOk 8
      ⟨415, 416, 32, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_381 :
    b6tm_00aaa_odBoxOk 8
      ⟨416, 417, 32, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_382 :
    b6tm_00aaa_odBoxOk 8
      ⟨417, 418, 32, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_383 :
    b6tm_00aaa_odBoxOk 8
      ⟨418, 419, 32, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_384 :
    b6tm_00aaa_odBoxOk 8
      ⟨419, 420, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_385 :
    b6tm_00aaa_odBoxOk 8
      ⟨420, 421, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_386 :
    b6tm_00aaa_odBoxOk 8
      ⟨421, 422, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_387 :
    b6tm_00aaa_odBoxOk 8
      ⟨422, 423, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_388 :
    b6tm_00aaa_odBoxOk 8
      ⟨423, 424, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_389 :
    b6tm_00aaa_odBoxOk 8
      ⟨424, 425, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_390 :
    b6tm_00aaa_odBoxOk 8
      ⟨425, 426, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_391 :
    b6tm_00aaa_odBoxOk 8
      ⟨426, 427, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_392 :
    b6tm_00aaa_odBoxOk 8
      ⟨427, 428, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_393 :
    b6tm_00aaa_odBoxOk 8
      ⟨428, 429, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_394 :
    b6tm_00aaa_odBoxOk 8
      ⟨429, 430, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_395 :
    b6tm_00aaa_odBoxOk 8
      ⟨430, 431, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_396 :
    b6tm_00aaa_odBoxOk 8
      ⟨431, 432, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_397 :
    b6tm_00aaa_odBoxOk 8
      ⟨432, 433, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_398 :
    b6tm_00aaa_odBoxOk 8
      ⟨433, 434, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_399 :
    b6tm_00aaa_odBoxOk 8
      ⟨434, 435, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_400 :
    b6tm_00aaa_odBoxOk 8
      ⟨435, 436, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_401 :
    b6tm_00aaa_odBoxOk 8
      ⟨436, 437, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_402 :
    b6tm_00aaa_odBoxOk 8
      ⟨437, 438, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_403 :
    b6tm_00aaa_odBoxOk 8
      ⟨438, 439, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_404 :
    b6tm_00aaa_odBoxOk 8
      ⟨439, 440, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_405 :
    b6tm_00aaa_odBoxOk 8
      ⟨440, 441, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_406 :
    b6tm_00aaa_odBoxOk 8
      ⟨441, 442, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_407 :
    b6tm_00aaa_odBoxOk 8
      ⟨442, 443, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_408 :
    b6tm_00aaa_odBoxOk 8
      ⟨443, 444, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_409 :
    b6tm_00aaa_odBoxOk 8
      ⟨444, 445, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_410 :
    b6tm_00aaa_odBoxOk 8
      ⟨445, 446, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_411 :
    b6tm_00aaa_odBoxOk 8
      ⟨446, 447, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_412 :
    b6tm_00aaa_odBoxOk 8
      ⟨447, 448, 32, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_413 :
    b6tm_00aaa_odBoxOk 8
      ⟨448, 449, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_414 :
    b6tm_00aaa_odBoxOk 8
      ⟨449, 450, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_415 :
    b6tm_00aaa_odBoxOk 8
      ⟨450, 451, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_416 :
    b6tm_00aaa_odBoxOk 8
      ⟨451, 452, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_417 :
    b6tm_00aaa_odBoxOk 8
      ⟨452, 453, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_418 :
    b6tm_00aaa_odBoxOk 8
      ⟨453, 454, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_419 :
    b6tm_00aaa_odBoxOk 8
      ⟨454, 455, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_420 :
    b6tm_00aaa_odBoxOk 8
      ⟨455, 456, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_421 :
    b6tm_00aaa_odBoxOk 8
      ⟨456, 457, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_422 :
    b6tm_00aaa_odBoxOk 8
      ⟨457, 458, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_423 :
    b6tm_00aaa_odBoxOk 8
      ⟨458, 459, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_424 :
    b6tm_00aaa_odBoxOk 8
      ⟨459, 460, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_425 :
    b6tm_00aaa_odBoxOk 8
      ⟨460, 461, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_426 :
    b6tm_00aaa_odBoxOk 8
      ⟨461, 462, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_427 :
    b6tm_00aaa_odBoxOk 8
      ⟨462, 463, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_428 :
    b6tm_00aaa_odBoxOk 8
      ⟨463, 464, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_429 :
    b6tm_00aaa_odBoxOk 8
      ⟨464, 465, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_430 :
    b6tm_00aaa_odBoxOk 8
      ⟨465, 466, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_431 :
    b6tm_00aaa_odBoxOk 8
      ⟨466, 467, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_432 :
    b6tm_00aaa_odBoxOk 8
      ⟨467, 468, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_433 :
    b6tm_00aaa_odBoxOk 8
      ⟨468, 469, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_434 :
    b6tm_00aaa_odBoxOk 8
      ⟨469, 470, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_435 :
    b6tm_00aaa_odBoxOk 8
      ⟨470, 471, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_436 :
    b6tm_00aaa_odBoxOk 8
      ⟨471, 472, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_437 :
    b6tm_00aaa_odBoxOk 8
      ⟨472, 473, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_438 :
    b6tm_00aaa_odBoxOk 8
      ⟨473, 474, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_439 :
    b6tm_00aaa_odBoxOk 8
      ⟨474, 475, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_440 :
    b6tm_00aaa_odBoxOk 8
      ⟨475, 476, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_441 :
    b6tm_00aaa_odBoxOk 8
      ⟨476, 477, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_442 :
    b6tm_00aaa_odBoxOk 8
      ⟨477, 478, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_443 :
    b6tm_00aaa_odBoxOk 8
      ⟨478, 479, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_444 :
    b6tm_00aaa_odBoxOk 8
      ⟨479, 480, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_445 :
    b6tm_00aaa_odBoxOk 8
      ⟨480, 481, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_446 :
    b6tm_00aaa_odBoxOk 8
      ⟨481, 482, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_447 :
    b6tm_00aaa_odBoxOk 8
      ⟨482, 483, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_448 :
    b6tm_00aaa_odBoxOk 8
      ⟨483, 484, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_449 :
    b6tm_00aaa_odBoxOk 8
      ⟨484, 485, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_450 :
    b6tm_00aaa_odBoxOk 8
      ⟨485, 486, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_451 :
    b6tm_00aaa_odBoxOk 8
      ⟨486, 487, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_452 :
    b6tm_00aaa_odBoxOk 8
      ⟨487, 488, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_453 :
    b6tm_00aaa_odBoxOk 8
      ⟨488, 489, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_454 :
    b6tm_00aaa_odBoxOk 8
      ⟨489, 490, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_455 :
    b6tm_00aaa_odBoxOk 8
      ⟨490, 491, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_456 :
    b6tm_00aaa_odBoxOk 8
      ⟨491, 492, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_457 :
    b6tm_00aaa_odBoxOk 8
      ⟨492, 493, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_458 :
    b6tm_00aaa_odBoxOk 8
      ⟨493, 494, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_459 :
    b6tm_00aaa_odBoxOk 8
      ⟨494, 495, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_460 :
    b6tm_00aaa_odBoxOk 8
      ⟨495, 496, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_461 :
    b6tm_00aaa_odBoxOk 8
      ⟨496, 497, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_462 :
    b6tm_00aaa_odBoxOk 8
      ⟨497, 498, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_463 :
    b6tm_00aaa_odBoxOk 8
      ⟨498, 499, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_464 :
    b6tm_00aaa_odBoxOk 8
      ⟨499, 500, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_465 :
    b6tm_00aaa_odBoxOk 8
      ⟨500, 501, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_466 :
    b6tm_00aaa_odBoxOk 8
      ⟨501, 502, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_467 :
    b6tm_00aaa_odBoxOk 8
      ⟨502, 503, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_468 :
    b6tm_00aaa_odBoxOk 8
      ⟨503, 504, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_469 :
    b6tm_00aaa_odBoxOk 8
      ⟨504, 505, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_470 :
    b6tm_00aaa_odBoxOk 8
      ⟨505, 506, 32, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_471 :
    b6tm_00aaa_odBoxOk 8
      ⟨506, 507, 32, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_472 :
    b6tm_00aaa_odBoxOk 8
      ⟨507, 508, 32, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_473 :
    b6tm_00aaa_odBoxOk 8
      ⟨508, 509, 32, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_474 :
    b6tm_00aaa_odBoxOk 8
      ⟨509, 510, 32, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_475 :
    b6tm_00aaa_odBoxOk 8
      ⟨510, 511, 32, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_476 :
    b6tm_00aaa_odBoxOk 8
      ⟨511, 512, 32, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_477 :
    b6tm_00aaa_odBoxOk 8
      ⟨512, 513, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_478 :
    b6tm_00aaa_odBoxOk 8
      ⟨513, 514, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_479 :
    b6tm_00aaa_odBoxOk 8
      ⟨514, 515, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_480 :
    b6tm_00aaa_odBoxOk 8
      ⟨515, 516, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_481 :
    b6tm_00aaa_odBoxOk 8
      ⟨516, 517, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_482 :
    b6tm_00aaa_odBoxOk 8
      ⟨517, 518, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_483 :
    b6tm_00aaa_odBoxOk 8
      ⟨518, 519, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_484 :
    b6tm_00aaa_odBoxOk 8
      ⟨519, 520, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_485 :
    b6tm_00aaa_odBoxOk 8
      ⟨520, 521, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_486 :
    b6tm_00aaa_odBoxOk 8
      ⟨521, 522, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_487 :
    b6tm_00aaa_odBoxOk 8
      ⟨522, 523, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_488 :
    b6tm_00aaa_odBoxOk 8
      ⟨523, 524, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_489 :
    b6tm_00aaa_odBoxOk 8
      ⟨524, 525, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_490 :
    b6tm_00aaa_odBoxOk 8
      ⟨525, 526, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_491 :
    b6tm_00aaa_odBoxOk 8
      ⟨526, 527, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_492 :
    b6tm_00aaa_odBoxOk 8
      ⟨527, 528, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_493 :
    b6tm_00aaa_odBoxOk 8
      ⟨528, 529, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_494 :
    b6tm_00aaa_odBoxOk 8
      ⟨529, 530, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_495 :
    b6tm_00aaa_odBoxOk 8
      ⟨530, 531, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_496 :
    b6tm_00aaa_odBoxOk 8
      ⟨531, 532, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_497 :
    b6tm_00aaa_odBoxOk 8
      ⟨532, 533, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_498 :
    b6tm_00aaa_odBoxOk 8
      ⟨533, 534, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_499 :
    b6tm_00aaa_odBoxOk 8
      ⟨534, 535, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_500 :
    b6tm_00aaa_odBoxOk 8
      ⟨535, 536, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_501 :
    b6tm_00aaa_odBoxOk 8
      ⟨536, 537, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_502 :
    b6tm_00aaa_odBoxOk 8
      ⟨537, 538, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_503 :
    b6tm_00aaa_odBoxOk 8
      ⟨538, 539, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_504 :
    b6tm_00aaa_odBoxOk 8
      ⟨539, 540, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_505 :
    b6tm_00aaa_odBoxOk 8
      ⟨540, 541, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_506 :
    b6tm_00aaa_odBoxOk 8
      ⟨541, 542, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_507 :
    b6tm_00aaa_odBoxOk 8
      ⟨542, 543, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_508 :
    b6tm_00aaa_odBoxOk 8
      ⟨543, 544, 32, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_509 :
    b6tm_00aaa_odBoxOk 8
      ⟨544, 545, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_510 :
    b6tm_00aaa_odBoxOk 8
      ⟨545, 546, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_511 :
    b6tm_00aaa_odBoxOk 8
      ⟨546, 547, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_512 :
    b6tm_00aaa_odBoxOk 8
      ⟨547, 548, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_513 :
    b6tm_00aaa_odBoxOk 8
      ⟨548, 549, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_514 :
    b6tm_00aaa_odBoxOk 8
      ⟨549, 550, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_515 :
    b6tm_00aaa_odBoxOk 8
      ⟨275, 276, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_516 :
    b6tm_00aaa_odBoxOk 8
      ⟨276, 277, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_517 :
    b6tm_00aaa_odBoxOk 8
      ⟨277, 278, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_518 :
    b6tm_00aaa_odBoxOk 8
      ⟨278, 279, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_519 :
    b6tm_00aaa_odBoxOk 8
      ⟨279, 280, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_520 :
    b6tm_00aaa_odBoxOk 8
      ⟨280, 281, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_521 :
    b6tm_00aaa_odBoxOk 8
      ⟨281, 282, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_522 :
    b6tm_00aaa_odBoxOk 8
      ⟨282, 283, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_523 :
    b6tm_00aaa_odBoxOk 8
      ⟨283, 284, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_524 :
    b6tm_00aaa_odBoxOk 8
      ⟨284, 285, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_525 :
    b6tm_00aaa_odBoxOk 8
      ⟨285, 286, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_526 :
    b6tm_00aaa_odBoxOk 8
      ⟨286, 287, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_527 :
    b6tm_00aaa_odBoxOk 8
      ⟨287, 288, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_528 :
    b6tm_00aaa_odBoxOk 8
      ⟨288, 289, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_529 :
    b6tm_00aaa_odBoxOk 8
      ⟨289, 290, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_530 :
    b6tm_00aaa_odBoxOk 8
      ⟨290, 291, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_531 :
    b6tm_00aaa_odBoxOk 8
      ⟨291, 292, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_532 :
    b6tm_00aaa_odBoxOk 8
      ⟨292, 293, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_533 :
    b6tm_00aaa_odBoxOk 8
      ⟨293, 294, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_534 :
    b6tm_00aaa_odBoxOk 8
      ⟨294, 295, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_535 :
    b6tm_00aaa_odBoxOk 8
      ⟨295, 296, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_536 :
    b6tm_00aaa_odBoxOk 8
      ⟨296, 297, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_537 :
    b6tm_00aaa_odBoxOk 8
      ⟨297, 298, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_538 :
    b6tm_00aaa_odBoxOk 8
      ⟨298, 299, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_539 :
    b6tm_00aaa_odBoxOk 8
      ⟨299, 300, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_540 :
    b6tm_00aaa_odBoxOk 8
      ⟨300, 301, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_541 :
    b6tm_00aaa_odBoxOk 8
      ⟨301, 302, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_542 :
    b6tm_00aaa_odBoxOk 8
      ⟨302, 303, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_543 :
    b6tm_00aaa_odBoxOk 8
      ⟨303, 304, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_544 :
    b6tm_00aaa_odBoxOk 8
      ⟨304, 305, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_545 :
    b6tm_00aaa_odBoxOk 8
      ⟨305, 306, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_546 :
    b6tm_00aaa_odBoxOk 8
      ⟨306, 307, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_547 :
    b6tm_00aaa_odBoxOk 8
      ⟨307, 308, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_548 :
    b6tm_00aaa_odBoxOk 8
      ⟨308, 309, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_549 :
    b6tm_00aaa_odBoxOk 8
      ⟨309, 310, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_550 :
    b6tm_00aaa_odBoxOk 8
      ⟨310, 311, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_551 :
    b6tm_00aaa_odBoxOk 8
      ⟨311, 312, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_552 :
    b6tm_00aaa_odBoxOk 8
      ⟨312, 313, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_553 :
    b6tm_00aaa_odBoxOk 8
      ⟨313, 314, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_554 :
    b6tm_00aaa_odBoxOk 8
      ⟨314, 315, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_555 :
    b6tm_00aaa_odBoxOk 8
      ⟨315, 316, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_556 :
    b6tm_00aaa_odBoxOk 8
      ⟨316, 317, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_557 :
    b6tm_00aaa_odBoxOk 8
      ⟨317, 318, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_558 :
    b6tm_00aaa_odBoxOk 8
      ⟨318, 319, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_559 :
    b6tm_00aaa_odBoxOk 8
      ⟨319, 320, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_560 :
    b6tm_00aaa_odBoxOk 8
      ⟨320, 321, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_561 :
    b6tm_00aaa_odBoxOk 8
      ⟨321, 322, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_562 :
    b6tm_00aaa_odBoxOk 8
      ⟨322, 323, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_563 :
    b6tm_00aaa_odBoxOk 8
      ⟨323, 325, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_564 :
    b6tm_00aaa_odBoxOk 8
      ⟨325, 327, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_565 :
    b6tm_00aaa_odBoxOk 8
      ⟨327, 329, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_566 :
    b6tm_00aaa_odBoxOk 8
      ⟨329, 331, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_567 :
    b6tm_00aaa_odBoxOk 8
      ⟨331, 333, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_568 :
    b6tm_00aaa_odBoxOk 8
      ⟨333, 335, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_569 :
    b6tm_00aaa_odBoxOk 8
      ⟨335, 337, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_570 :
    b6tm_00aaa_odBoxOk 8
      ⟨337, 339, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_571 :
    b6tm_00aaa_odBoxOk 8
      ⟨339, 341, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_572 :
    b6tm_00aaa_odBoxOk 8
      ⟨341, 343, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_573 :
    b6tm_00aaa_odBoxOk 8
      ⟨343, 345, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_574 :
    b6tm_00aaa_odBoxOk 8
      ⟨345, 347, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_575 :
    b6tm_00aaa_odBoxOk 8
      ⟨347, 349, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_576 :
    b6tm_00aaa_odBoxOk 8
      ⟨349, 351, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_577 :
    b6tm_00aaa_odBoxOk 8
      ⟨351, 353, 16, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_578 :
    b6tm_00aaa_odBoxOk 8
      ⟨353, 355, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_579 :
    b6tm_00aaa_odBoxOk 8
      ⟨355, 357, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_580 :
    b6tm_00aaa_odBoxOk 8
      ⟨357, 359, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_581 :
    b6tm_00aaa_odBoxOk 8
      ⟨359, 361, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_582 :
    b6tm_00aaa_odBoxOk 8
      ⟨361, 363, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_583 :
    b6tm_00aaa_odBoxOk 8
      ⟨363, 365, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_584 :
    b6tm_00aaa_odBoxOk 8
      ⟨365, 367, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_585 :
    b6tm_00aaa_odBoxOk 8
      ⟨367, 369, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_586 :
    b6tm_00aaa_odBoxOk 8
      ⟨369, 371, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_587 :
    b6tm_00aaa_odBoxOk 8
      ⟨371, 373, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_588 :
    b6tm_00aaa_odBoxOk 8
      ⟨373, 375, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_589 :
    b6tm_00aaa_odBoxOk 8
      ⟨375, 377, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_590 :
    b6tm_00aaa_odBoxOk 8
      ⟨377, 379, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_591 :
    b6tm_00aaa_odBoxOk 8
      ⟨379, 381, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_592 :
    b6tm_00aaa_odBoxOk 8
      ⟨381, 383, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_593 :
    b6tm_00aaa_odBoxOk 8
      ⟨383, 385, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_594 :
    b6tm_00aaa_odBoxOk 8
      ⟨385, 387, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_595 :
    b6tm_00aaa_odBoxOk 8
      ⟨387, 389, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_596 :
    b6tm_00aaa_odBoxOk 8
      ⟨389, 391, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_597 :
    b6tm_00aaa_odBoxOk 8
      ⟨391, 393, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_598 :
    b6tm_00aaa_odBoxOk 8
      ⟨393, 395, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_599 :
    b6tm_00aaa_odBoxOk 8
      ⟨395, 397, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_600 :
    b6tm_00aaa_odBoxOk 8
      ⟨397, 401, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_601 :
    b6tm_00aaa_odBoxOk 8
      ⟨401, 405, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_602 :
    b6tm_00aaa_odBoxOk 8
      ⟨405, 409, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_603 :
    b6tm_00aaa_odBoxOk 8
      ⟨409, 413, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_604 :
    b6tm_00aaa_odBoxOk 8
      ⟨413, 417, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_605 :
    b6tm_00aaa_odBoxOk 8
      ⟨417, 421, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_606 :
    b6tm_00aaa_odBoxOk 8
      ⟨421, 425, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_607 :
    b6tm_00aaa_odBoxOk 8
      ⟨425, 429, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_608 :
    b6tm_00aaa_odBoxOk 8
      ⟨429, 433, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_609 :
    b6tm_00aaa_odBoxOk 8
      ⟨433, 437, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_610 :
    b6tm_00aaa_odBoxOk 8
      ⟨437, 441, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_611 :
    b6tm_00aaa_odBoxOk 8
      ⟨441, 445, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_612 :
    b6tm_00aaa_odBoxOk 8
      ⟨445, 449, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_613 :
    b6tm_00aaa_odBoxOk 8
      ⟨449, 453, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_614 :
    b6tm_00aaa_odBoxOk 8
      ⟨453, 457, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_615 :
    b6tm_00aaa_odBoxOk 8
      ⟨457, 461, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_616 :
    b6tm_00aaa_odBoxOk 8
      ⟨461, 465, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_617 :
    b6tm_00aaa_odBoxOk 8
      ⟨465, 469, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_618 :
    b6tm_00aaa_odBoxOk 8
      ⟨469, 473, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_619 :
    b6tm_00aaa_odBoxOk 8
      ⟨473, 477, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_620 :
    b6tm_00aaa_odBoxOk 8
      ⟨477, 481, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_621 :
    b6tm_00aaa_odBoxOk 8
      ⟨481, 485, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_622 :
    b6tm_00aaa_odBoxOk 8
      ⟨485, 489, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_623 :
    b6tm_00aaa_odBoxOk 8
      ⟨489, 493, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_624 :
    b6tm_00aaa_odBoxOk 8
      ⟨493, 497, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_625 :
    b6tm_00aaa_odBoxOk 8
      ⟨497, 501, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_626 :
    b6tm_00aaa_odBoxOk 8
      ⟨501, 505, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_627 :
    b6tm_00aaa_odBoxOk 8
      ⟨505, 509, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_628 :
    b6tm_00aaa_odBoxOk 8
      ⟨509, 513, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_629 :
    b6tm_00aaa_odBoxOk 8
      ⟨513, 517, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_630 :
    b6tm_00aaa_odBoxOk 8
      ⟨517, 521, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_631 :
    b6tm_00aaa_odBoxOk 8
      ⟨521, 525, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_632 :
    b6tm_00aaa_odBoxOk 8
      ⟨525, 529, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_633 :
    b6tm_00aaa_odBoxOk 8
      ⟨529, 533, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_634 :
    b6tm_00aaa_odBoxOk 8
      ⟨533, 537, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_635 :
    b6tm_00aaa_odBoxOk 8
      ⟨537, 541, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_636 :
    b6tm_00aaa_odBoxOk 8
      ⟨541, 549, 16, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_637 :
    b6tm_00aaa_odBoxOk 8
      ⟨549, 557, 16, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_638 :
    b6tm_00aaa_odBoxOk 8
      ⟨557, 565, 16, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_639 :
    b6tm_00aaa_odBoxOk 8
      ⟨565, 573, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_640 :
    b6tm_00aaa_odBoxOk 8
      ⟨573, 581, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_641 :
    b6tm_00aaa_odBoxOk 8
      ⟨581, 589, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_642 :
    b6tm_00aaa_odBoxOk 8
      ⟨589, 597, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_643 :
    b6tm_00aaa_odBoxOk 8
      ⟨597, 605, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_644 :
    b6tm_00aaa_odBoxOk 8
      ⟨605, 613, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_645 :
    b6tm_00aaa_odBoxOk 8
      ⟨613, 621, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_646 :
    b6tm_00aaa_odBoxOk 8
      ⟨621, 629, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_647 :
    b6tm_00aaa_odBoxOk 8
      ⟨629, 637, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_648 :
    b6tm_00aaa_odBoxOk 8
      ⟨637, 645, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_649 :
    b6tm_00aaa_odBoxOk 8
      ⟨645, 653, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_650 :
    b6tm_00aaa_odBoxOk 8
      ⟨653, 661, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_651 :
    b6tm_00aaa_odBoxOk 8
      ⟨661, 669, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_652 :
    b6tm_00aaa_odBoxOk 8
      ⟨669, 677, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_653 :
    b6tm_00aaa_odBoxOk 8
      ⟨677, 685, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_654 :
    b6tm_00aaa_odBoxOk 8
      ⟨685, 693, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_655 :
    b6tm_00aaa_odBoxOk 8
      ⟨693, 701, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_656 :
    b6tm_00aaa_odBoxOk 8
      ⟨701, 709, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_657 :
    b6tm_00aaa_odBoxOk 8
      ⟨709, 717, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_658 :
    b6tm_00aaa_odBoxOk 8
      ⟨717, 725, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_659 :
    b6tm_00aaa_odBoxOk 8
      ⟨725, 733, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_660 :
    b6tm_00aaa_odBoxOk 8
      ⟨733, 741, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_661 :
    b6tm_00aaa_odBoxOk 8
      ⟨741, 749, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_662 :
    b6tm_00aaa_odBoxOk 8
      ⟨749, 757, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_663 :
    b6tm_00aaa_odBoxOk 8
      ⟨757, 765, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_664 :
    b6tm_00aaa_odBoxOk 8
      ⟨765, 773, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_665 :
    b6tm_00aaa_odBoxOk 8
      ⟨773, 781, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_666 :
    b6tm_00aaa_odBoxOk 8
      ⟨781, 789, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_667 :
    b6tm_00aaa_odBoxOk 8
      ⟨789, 797, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_668 :
    b6tm_00aaa_odBoxOk 8
      ⟨797, 805, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_669 :
    b6tm_00aaa_odBoxOk 8
      ⟨805, 813, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_670 :
    b6tm_00aaa_odBoxOk 8
      ⟨813, 821, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_671 :
    b6tm_00aaa_odBoxOk 8
      ⟨821, 829, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_672 :
    b6tm_00aaa_odBoxOk 8
      ⟨829, 837, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_673 :
    b6tm_00aaa_odBoxOk 8
      ⟨837, 853, 16, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_674 :
    b6tm_00aaa_odBoxOk 8
      ⟨853, 869, 16, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_675 :
    b6tm_00aaa_odBoxOk 8
      ⟨869, 885, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_676 :
    b6tm_00aaa_odBoxOk 8
      ⟨885, 901, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_677 :
    b6tm_00aaa_odBoxOk 8
      ⟨901, 917, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_678 :
    b6tm_00aaa_odBoxOk 8
      ⟨917, 933, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_679 :
    b6tm_00aaa_odBoxOk 8
      ⟨1866, 1893, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_680 :
    b6tm_00aaa_odBoxOk 8
      ⟨1893, 1920, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00aaa_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      2431 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      9 1 (b6tm_00aaa_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_59 <|
  hr
private theorem b6tm_00aaa_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      2514 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      2431 256 (b6tm_00aaa_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_119 <|
  hr
private theorem b6tm_00aaa_od8_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      2574 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      2514 256 (b6tm_00aaa_od8_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_179 <|
  hr
private theorem b6tm_00aaa_od8_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      1318 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      2574 256 (b6tm_00aaa_od8_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_239 <|
  hr
private theorem b6tm_00aaa_od8_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      699 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      1318 128 (b6tm_00aaa_od8_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_299 <|
  hr
private theorem b6tm_00aaa_od8_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      395 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      699 64 (b6tm_00aaa_od8_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_359 <|
  hr
private theorem b6tm_00aaa_od8_ok_s6 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      455 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      395 32 (b6tm_00aaa_od8_boxes_c6 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_377 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_378 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_379 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_380 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_381 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_382 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_383 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_384 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_385 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_386 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_387 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_388 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_389 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_390 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_391 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_392 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_393 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_394 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_395 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_396 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_397 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_398 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_399 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_400 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_401 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_402 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_403 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_404 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_405 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_406 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_407 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_408 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_409 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_410 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_411 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_412 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_413 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_414 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_415 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_416 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_417 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_418 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_419 <|
  hr
private theorem b6tm_00aaa_od8_ok_s7 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      515 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      455 32 (b6tm_00aaa_od8_boxes_c7 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_420 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_421 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_422 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_423 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_424 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_425 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_426 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_427 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_428 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_429 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_430 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_431 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_432 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_433 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_434 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_435 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_436 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_437 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_438 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_439 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_440 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_441 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_442 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_443 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_444 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_445 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_446 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_447 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_448 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_449 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_450 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_451 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_452 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_453 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_454 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_455 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_456 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_457 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_458 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_459 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_460 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_461 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_462 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_463 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_464 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_465 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_466 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_467 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_468 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_469 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_470 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_471 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_472 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_473 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_474 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_475 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_476 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_477 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_478 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_479 <|
  hr
private theorem b6tm_00aaa_od8_ok_s8 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      300 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      515 32 (b6tm_00aaa_od8_boxes_c8 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_480 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_481 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_482 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_483 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_484 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_485 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_486 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_487 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_488 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_489 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_490 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_491 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_492 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_493 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_494 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_495 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_496 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_497 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_498 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_499 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_500 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_501 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_502 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_503 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_504 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_505 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_506 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_507 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_508 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_509 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_510 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_511 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_512 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_513 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_514 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_515 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_516 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_517 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_518 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_519 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_520 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_521 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_522 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_523 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_524 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_525 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_526 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_527 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_528 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_529 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_530 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_531 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_532 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_533 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_534 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_535 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_536 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_537 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_538 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_539 <|
  hr
private theorem b6tm_00aaa_od8_ok_s9 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      397 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      300 16 (b6tm_00aaa_od8_boxes_c9 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_540 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_541 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_542 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_543 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_544 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_545 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_546 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_547 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_548 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_549 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_550 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_551 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_552 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_553 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_554 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_555 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_556 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_557 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_558 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_559 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_560 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_561 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_562 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_563 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_564 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_565 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_566 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_567 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_568 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_569 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_570 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_571 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_572 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_573 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_574 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_575 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_576 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_577 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_578 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_579 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_580 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_581 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_582 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_583 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_584 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_585 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_586 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_587 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_588 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_589 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_590 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_591 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_592 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_593 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_594 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_595 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_596 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_597 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_598 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_599 <|
  hr
private theorem b6tm_00aaa_od8_ok_s10 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      733 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      397 16 (b6tm_00aaa_od8_boxes_c10 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_600 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_601 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_602 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_603 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_604 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_605 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_606 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_607 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_608 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_609 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_610 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_611 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_612 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_613 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_614 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_615 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_616 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_617 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_618 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_619 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_620 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_621 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_622 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_623 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_624 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_625 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_626 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_627 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_628 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_629 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_630 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_631 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_632 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_633 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_634 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_635 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_636 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_637 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_638 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_639 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_640 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_641 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_642 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_643 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_644 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_645 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_646 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_647 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_648 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_649 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_650 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_651 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_652 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_653 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_654 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_655 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_656 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_657 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_658 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_659 <|
  hr
private theorem b6tm_00aaa_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      733 16 b6tm_00aaa_od8_boxes_c11 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_660 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_661 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_662 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_663 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_664 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_665 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_666 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_667 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_668 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_669 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_670 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_671 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_672 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_673 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_674 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_675 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_676 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_677 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_678 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_679 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00aaa_od8_680 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6tm_00aaa_od8_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00aaa_pPos b6tm_00aaa_pNeg b6tm_00aaa_pPosCol b6tm_00aaa_pNegCol
      82720 82727 223840 223850 160000 8
      60 1
      9 1 b6tm_00aaa_od8_boxes = true :=
  b6tm_00aaa_od8_ok_s0 <|
  b6tm_00aaa_od8_ok_s1 <|
  b6tm_00aaa_od8_ok_s2 <|
  b6tm_00aaa_od8_ok_s3 <|
  b6tm_00aaa_od8_ok_s4 <|
  b6tm_00aaa_od8_ok_s5 <|
  b6tm_00aaa_od8_ok_s6 <|
  b6tm_00aaa_od8_ok_s7 <|
  b6tm_00aaa_od8_ok_s8 <|
  b6tm_00aaa_od8_ok_s9 <|
  b6tm_00aaa_od8_ok_s10 <|
  b6tm_00aaa_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
