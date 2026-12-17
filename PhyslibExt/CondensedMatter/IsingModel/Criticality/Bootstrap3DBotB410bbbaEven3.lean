/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbaCore

/-!
# Mixed Even Chunk 3 for `[0.5177,0.51805]x[1.37375,1.375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b4_10bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbba_ev6_0 :
    b4_10bbba_evBoxOk 6 ⟨896, 897, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_1 :
    b4_10bbba_evBoxOk 6 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_2 :
    b4_10bbba_evBoxOk 6 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_3 :
    b4_10bbba_evBoxOk 6 ⟨450, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_4 :
    b4_10bbba_evBoxOk 6 ⟨451, 452, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_5 :
    b4_10bbba_evBoxOk 6 ⟨452, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_6 :
    b4_10bbba_evBoxOk 6 ⟨453, 454, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_7 :
    b4_10bbba_evBoxOk 6 ⟨454, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_8 :
    b4_10bbba_evBoxOk 6 ⟨455, 456, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_9 :
    b4_10bbba_evBoxOk 6 ⟨228, 229, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_10 :
    b4_10bbba_evBoxOk 6 ⟨229, 230, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_11 :
    b4_10bbba_evBoxOk 6 ⟨230, 231, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_12 :
    b4_10bbba_evBoxOk 6 ⟨231, 232, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_13 :
    b4_10bbba_evBoxOk 6 ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_14 :
    b4_10bbba_evBoxOk 6 ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_15 :
    b4_10bbba_evBoxOk 6 ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_16 :
    b4_10bbba_evBoxOk 6 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_17 :
    b4_10bbba_evBoxOk 6 ⟨236, 237, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_18 :
    b4_10bbba_evBoxOk 6 ⟨237, 238, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_19 :
    b4_10bbba_evBoxOk 6 ⟨238, 239, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_20 :
    b4_10bbba_evBoxOk 6 ⟨239, 240, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_21 :
    b4_10bbba_evBoxOk 6 ⟨240, 241, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_22 :
    b4_10bbba_evBoxOk 6 ⟨241, 242, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_23 :
    b4_10bbba_evBoxOk 6 ⟨242, 243, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_24 :
    b4_10bbba_evBoxOk 6 ⟨243, 244, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_25 :
    b4_10bbba_evBoxOk 6 ⟨122, 123, 16, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_26 :
    b4_10bbba_evBoxOk 6 ⟨123, 124, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_27 :
    b4_10bbba_evBoxOk 6 ⟨124, 125, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_28 :
    b4_10bbba_evBoxOk 6 ⟨125, 126, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_29 :
    b4_10bbba_evBoxOk 6 ⟨126, 127, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_30 :
    b4_10bbba_evBoxOk 6 ⟨127, 128, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_31 :
    b4_10bbba_evBoxOk 6 ⟨128, 129, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_32 :
    b4_10bbba_evBoxOk 6 ⟨129, 130, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_33 :
    b4_10bbba_evBoxOk 6 ⟨130, 131, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_34 :
    b4_10bbba_evBoxOk 6 ⟨131, 132, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_35 :
    b4_10bbba_evBoxOk 6 ⟨132, 133, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_36 :
    b4_10bbba_evBoxOk 6 ⟨133, 134, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_37 :
    b4_10bbba_evBoxOk 6 ⟨134, 135, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_38 :
    b4_10bbba_evBoxOk 6 ⟨135, 136, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_39 :
    b4_10bbba_evBoxOk 6 ⟨136, 137, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_40 :
    b4_10bbba_evBoxOk 6 ⟨137, 138, 16, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_41 :
    b4_10bbba_evBoxOk 6 ⟨138, 139, 16, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_42 :
    b4_10bbba_evBoxOk 6 ⟨278, 279, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_43 :
    b4_10bbba_evBoxOk 6 ⟨279, 280, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_44 :
    b4_10bbba_evBoxOk 6 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_45 :
    b4_10bbba_evBoxOk 6 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_46 :
    b4_10bbba_evBoxOk 6 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_47 :
    b4_10bbba_evBoxOk 6 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_48 :
    b4_10bbba_evBoxOk 6 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_49 :
    b4_10bbba_evBoxOk 6 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_50 :
    b4_10bbba_evBoxOk 6 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_51 :
    b4_10bbba_evBoxOk 6 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_52 :
    b4_10bbba_evBoxOk 6 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_53 :
    b4_10bbba_evBoxOk 6 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_54 :
    b4_10bbba_evBoxOk 6 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_55 :
    b4_10bbba_evBoxOk 6 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_56 :
    b4_10bbba_evBoxOk 6 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_57 :
    b4_10bbba_evBoxOk 6 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_58 :
    b4_10bbba_evBoxOk 6 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_59 :
    b4_10bbba_evBoxOk 6 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_60 :
    b4_10bbba_evBoxOk 6 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_61 :
    b4_10bbba_evBoxOk 6 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_62 :
    b4_10bbba_evBoxOk 6 ⟨298, 299, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_63 :
    b4_10bbba_evBoxOk 6 ⟨299, 300, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_64 :
    b4_10bbba_evBoxOk 6 ⟨300, 301, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_65 :
    b4_10bbba_evBoxOk 6 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_66 :
    b4_10bbba_evBoxOk 6 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_67 :
    b4_10bbba_evBoxOk 6 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_68 :
    b4_10bbba_evBoxOk 6 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_69 :
    b4_10bbba_evBoxOk 6 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_70 :
    b4_10bbba_evBoxOk 6 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_71 :
    b4_10bbba_evBoxOk 6 ⟨608, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_72 :
    b4_10bbba_evBoxOk 6 ⟨609, 610, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_73 :
    b4_10bbba_evBoxOk 6 ⟨610, 611, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_74 :
    b4_10bbba_evBoxOk 6 ⟨611, 612, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_75 :
    b4_10bbba_evBoxOk 6 ⟨612, 613, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_76 :
    b4_10bbba_evBoxOk 6 ⟨613, 614, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_77 :
    b4_10bbba_evBoxOk 6 ⟨614, 615, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_78 :
    b4_10bbba_evBoxOk 6 ⟨615, 616, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_79 :
    b4_10bbba_evBoxOk 6 ⟨616, 617, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_80 :
    b4_10bbba_evBoxOk 6 ⟨617, 618, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_81 :
    b4_10bbba_evBoxOk 6 ⟨618, 619, 64, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_82 :
    b4_10bbba_evBoxOk 6 ⟨1238, 1239, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_83 :
    b4_10bbba_evBoxOk 6 ⟨1239, 1240, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_84 :
    b4_10bbba_evBoxOk 6 ⟨1240, 1241, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_85 :
    b4_10bbba_evBoxOk 6 ⟨1241, 1242, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_86 :
    b4_10bbba_evBoxOk 6 ⟨1242, 1243, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_87 :
    b4_10bbba_evBoxOk 6 ⟨1243, 1244, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_88 :
    b4_10bbba_evBoxOk 6 ⟨1244, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_89 :
    b4_10bbba_evBoxOk 6 ⟨1245, 1246, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_90 :
    b4_10bbba_evBoxOk 6 ⟨1246, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_91 :
    b4_10bbba_evBoxOk 6 ⟨1247, 1248, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_92 :
    b4_10bbba_evBoxOk 6 ⟨1248, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_93 :
    b4_10bbba_evBoxOk 6 ⟨1249, 1250, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_94 :
    b4_10bbba_evBoxOk 6 ⟨1250, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_95 :
    b4_10bbba_evBoxOk 6 ⟨1251, 1252, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_96 :
    b4_10bbba_evBoxOk 6 ⟨1252, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_97 :
    b4_10bbba_evBoxOk 6 ⟨1253, 1254, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_98 :
    b4_10bbba_evBoxOk 6 ⟨1254, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_99 :
    b4_10bbba_evBoxOk 6 ⟨1255, 1256, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_100 :
    b4_10bbba_evBoxOk 6 ⟨1256, 1257, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_101 :
    b4_10bbba_evBoxOk 6 ⟨1257, 1258, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_102 :
    b4_10bbba_evBoxOk 6 ⟨1258, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_103 :
    b4_10bbba_evBoxOk 6 ⟨1259, 1260, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_104 :
    b4_10bbba_evBoxOk 6 ⟨1260, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_105 :
    b4_10bbba_evBoxOk 6 ⟨1261, 1262, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_106 :
    b4_10bbba_evBoxOk 6 ⟨1262, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_107 :
    b4_10bbba_evBoxOk 6 ⟨1263, 1264, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_108 :
    b4_10bbba_evBoxOk 6 ⟨1264, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_109 :
    b4_10bbba_evBoxOk 6 ⟨1265, 1266, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_110 :
    b4_10bbba_evBoxOk 6 ⟨1266, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_111 :
    b4_10bbba_evBoxOk 6 ⟨1267, 1269, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_112 :
    b4_10bbba_evBoxOk 6 ⟨1269, 1271, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_113 :
    b4_10bbba_evBoxOk 6 ⟨1271, 1273, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_114 :
    b4_10bbba_evBoxOk 6 ⟨1273, 1275, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_115 :
    b4_10bbba_evBoxOk 6 ⟨1275, 1277, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_116 :
    b4_10bbba_evBoxOk 6 ⟨1277, 1279, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_117 :
    b4_10bbba_evBoxOk 6 ⟨1279, 1281, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_118 :
    b4_10bbba_evBoxOk 6 ⟨1281, 1283, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_119 :
    b4_10bbba_evBoxOk 6 ⟨1283, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_120 :
    b4_10bbba_evBoxOk 6 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_121 :
    b4_10bbba_evBoxOk 6 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_122 :
    b4_10bbba_evBoxOk 6 ⟨1289, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_123 :
    b4_10bbba_evBoxOk 6 ⟨1291, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_124 :
    b4_10bbba_evBoxOk 6 ⟨1293, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_125 :
    b4_10bbba_evBoxOk 6 ⟨1295, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_126 :
    b4_10bbba_evBoxOk 6 ⟨1297, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_127 :
    b4_10bbba_evBoxOk 6 ⟨1299, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_128 :
    b4_10bbba_evBoxOk 6 ⟨1301, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_129 :
    b4_10bbba_evBoxOk 6 ⟨1303, 1307, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_130 :
    b4_10bbba_evBoxOk 6 ⟨1307, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_131 :
    b4_10bbba_evBoxOk 6 ⟨1311, 1315, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_132 :
    b4_10bbba_evBoxOk 6 ⟨1315, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_133 :
    b4_10bbba_evBoxOk 6 ⟨1319, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_134 :
    b4_10bbba_evBoxOk 6 ⟨1323, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_135 :
    b4_10bbba_evBoxOk 6 ⟨1327, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_136 :
    b4_10bbba_evBoxOk 6 ⟨1331, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_137 :
    b4_10bbba_evBoxOk 6 ⟨1335, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_138 :
    b4_10bbba_evBoxOk 6 ⟨1339, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_139 :
    b4_10bbba_evBoxOk 6 ⟨1343, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_140 :
    b4_10bbba_evBoxOk 6 ⟨1347, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_141 :
    b4_10bbba_evBoxOk 6 ⟨1351, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_142 :
    b4_10bbba_evBoxOk 6 ⟨1355, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_143 :
    b4_10bbba_evBoxOk 6 ⟨1359, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_144 :
    b4_10bbba_evBoxOk 6 ⟨1363, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_145 :
    b4_10bbba_evBoxOk 6 ⟨1367, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_146 :
    b4_10bbba_evBoxOk 6 ⟨1371, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_147 :
    b4_10bbba_evBoxOk 6 ⟨1375, 1379, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_148 :
    b4_10bbba_evBoxOk 6 ⟨1379, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_149 :
    b4_10bbba_evBoxOk 6 ⟨1383, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_150 :
    b4_10bbba_evBoxOk 6 ⟨1387, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_151 :
    b4_10bbba_evBoxOk 6 ⟨1391, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_152 :
    b4_10bbba_evBoxOk 6 ⟨1395, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_153 :
    b4_10bbba_evBoxOk 6 ⟨1399, 1403, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_154 :
    b4_10bbba_evBoxOk 6 ⟨1403, 1407, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_155 :
    b4_10bbba_evBoxOk 6 ⟨1407, 1411, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_156 :
    b4_10bbba_evBoxOk 6 ⟨1411, 1415, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_157 :
    b4_10bbba_evBoxOk 6 ⟨1415, 1419, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_158 :
    b4_10bbba_evBoxOk 6 ⟨1419, 1423, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_159 :
    b4_10bbba_evBoxOk 6 ⟨1423, 1431, 128, 19, 8, 2⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_160 :
    b4_10bbba_evBoxOk 6 ⟨1431, 1439, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_161 :
    b4_10bbba_evBoxOk 6 ⟨1439, 1447, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_162 :
    b4_10bbba_evBoxOk 6 ⟨1447, 1455, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_163 :
    b4_10bbba_evBoxOk 6 ⟨1455, 1463, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_164 :
    b4_10bbba_evBoxOk 6 ⟨1463, 1471, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_165 :
    b4_10bbba_evBoxOk 6 ⟨1471, 1479, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_166 :
    b4_10bbba_evBoxOk 6 ⟨1479, 1487, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_167 :
    b4_10bbba_evBoxOk 6 ⟨1487, 1495, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_168 :
    b4_10bbba_evBoxOk 6 ⟨1495, 1503, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_169 :
    b4_10bbba_evBoxOk 6 ⟨1503, 1511, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_170 :
    b4_10bbba_evBoxOk 6 ⟨1511, 1519, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_171 :
    b4_10bbba_evBoxOk 6 ⟨1519, 1527, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_172 :
    b4_10bbba_evBoxOk 6 ⟨1527, 1535, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_173 :
    b4_10bbba_evBoxOk 6 ⟨1535, 1543, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_174 :
    b4_10bbba_evBoxOk 6 ⟨1543, 1551, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_175 :
    b4_10bbba_evBoxOk 6 ⟨1551, 1559, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_176 :
    b4_10bbba_evBoxOk 6 ⟨1559, 1567, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_177 :
    b4_10bbba_evBoxOk 6 ⟨1567, 1575, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_178 :
    b4_10bbba_evBoxOk 6 ⟨1575, 1583, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_179 :
    b4_10bbba_evBoxOk 6 ⟨1583, 1591, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_180 :
    b4_10bbba_evBoxOk 6 ⟨1591, 1599, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_181 :
    b4_10bbba_evBoxOk 6 ⟨1599, 1607, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_182 :
    b4_10bbba_evBoxOk 6 ⟨1607, 1615, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_183 :
    b4_10bbba_evBoxOk 6 ⟨1615, 1623, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_184 :
    b4_10bbba_evBoxOk 6 ⟨1623, 1631, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_185 :
    b4_10bbba_evBoxOk 6 ⟨1631, 1639, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_186 :
    b4_10bbba_evBoxOk 6 ⟨1639, 1647, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_187 :
    b4_10bbba_evBoxOk 6 ⟨1647, 1655, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_188 :
    b4_10bbba_evBoxOk 6 ⟨1655, 1663, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_189 :
    b4_10bbba_evBoxOk 6 ⟨1663, 1671, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_190 :
    b4_10bbba_evBoxOk 6 ⟨1671, 1679, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_191 :
    b4_10bbba_evBoxOk 6 ⟨1679, 1687, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_192 :
    b4_10bbba_evBoxOk 6 ⟨1687, 1695, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_193 :
    b4_10bbba_evBoxOk 6 ⟨1695, 1703, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_194 :
    b4_10bbba_evBoxOk 6 ⟨1703, 1711, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_195 :
    b4_10bbba_evBoxOk 6 ⟨1711, 1719, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_196 :
    b4_10bbba_evBoxOk 6 ⟨1719, 1727, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_197 :
    b4_10bbba_evBoxOk 6 ⟨1727, 1735, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_198 :
    b4_10bbba_evBoxOk 6 ⟨1735, 1743, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_199 :
    b4_10bbba_evBoxOk 6 ⟨1743, 1751, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_200 :
    b4_10bbba_evBoxOk 6 ⟨1751, 1759, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_201 :
    b4_10bbba_evBoxOk 6 ⟨1759, 1767, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_202 :
    b4_10bbba_evBoxOk 6 ⟨1767, 1783, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_203 :
    b4_10bbba_evBoxOk 6 ⟨1783, 1799, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_204 :
    b4_10bbba_evBoxOk 6 ⟨1799, 1815, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_205 :
    b4_10bbba_evBoxOk 6 ⟨1815, 1831, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_206 :
    b4_10bbba_evBoxOk 6 ⟨1831, 1847, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_207 :
    b4_10bbba_evBoxOk 6 ⟨1847, 1863, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_208 :
    b4_10bbba_evBoxOk 6 ⟨1863, 1879, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_209 :
    b4_10bbba_evBoxOk 6 ⟨1879, 1895, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_210 :
    b4_10bbba_evBoxOk 6 ⟨1895, 1911, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_211 :
    b4_10bbba_evBoxOk 6 ⟨1911, 1927, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_212 :
    b4_10bbba_evBoxOk 6 ⟨1927, 1943, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_213 :
    b4_10bbba_evBoxOk 6 ⟨1943, 1959, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_214 :
    b4_10bbba_evBoxOk 6 ⟨1959, 1975, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_215 :
    b4_10bbba_evBoxOk 6 ⟨1975, 1991, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_216 :
    b4_10bbba_evBoxOk 6 ⟨1991, 2007, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_217 :
    b4_10bbba_evBoxOk 6 ⟨2007, 2023, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_218 :
    b4_10bbba_evBoxOk 6 ⟨2023, 2039, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_219 :
    b4_10bbba_evBoxOk 6 ⟨2039, 2055, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_220 :
    b4_10bbba_evBoxOk 6 ⟨2055, 2071, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_221 :
    b4_10bbba_evBoxOk 6 ⟨2071, 2087, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_222 :
    b4_10bbba_evBoxOk 6 ⟨2087, 2103, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_223 :
    b4_10bbba_evBoxOk 6 ⟨2103, 2119, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_224 :
    b4_10bbba_evBoxOk 6 ⟨2119, 2151, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_225 :
    b4_10bbba_evBoxOk 6 ⟨2151, 2183, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_226 :
    b4_10bbba_evBoxOk 6 ⟨2183, 2215, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_227 :
    b4_10bbba_evBoxOk 6 ⟨2215, 2247, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_228 :
    b4_10bbba_evBoxOk 6 ⟨2247, 2279, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_229 :
    b4_10bbba_evBoxOk 6 ⟨2279, 2311, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_230 :
    b4_10bbba_evBoxOk 6 ⟨2311, 2343, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_231 :
    b4_10bbba_evBoxOk 6 ⟨2343, 2375, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_232 :
    b4_10bbba_evBoxOk 6 ⟨2375, 2407, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_233 :
    b4_10bbba_evBoxOk 6 ⟨2407, 2439, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_234 :
    b4_10bbba_evBoxOk 6 ⟨2439, 2471, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_235 :
    b4_10bbba_evBoxOk 6 ⟨2471, 2503, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_236 :
    b4_10bbba_evBoxOk 6 ⟨2503, 2535, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_237 :
    b4_10bbba_evBoxOk 6 ⟨2535, 2567, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_238 :
    b4_10bbba_evBoxOk 6 ⟨2567, 2599, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_239 :
    b4_10bbba_evBoxOk 6 ⟨2599, 2631, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_240 :
    b4_10bbba_evBoxOk 6 ⟨2631, 2663, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_241 :
    b4_10bbba_evBoxOk 6 ⟨2663, 2695, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_242 :
    b4_10bbba_evBoxOk 6 ⟨2695, 2727, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_243 :
    b4_10bbba_evBoxOk 6 ⟨2727, 2759, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_244 :
    b4_10bbba_evBoxOk 6 ⟨2759, 2823, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_245 :
    b4_10bbba_evBoxOk 6 ⟨2823, 2887, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_246 :
    b4_10bbba_evBoxOk 6 ⟨2887, 2951, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_247 :
    b4_10bbba_evBoxOk 6 ⟨2951, 3015, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_248 :
    b4_10bbba_evBoxOk 6 ⟨3015, 3079, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_249 :
    b4_10bbba_evBoxOk 6 ⟨3079, 3143, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_250 :
    b4_10bbba_evBoxOk 6 ⟨3143, 3207, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_251 :
    b4_10bbba_evBoxOk 6 ⟨3207, 3271, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_252 :
    b4_10bbba_evBoxOk 6 ⟨3271, 3335, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_253 :
    b4_10bbba_evBoxOk 6 ⟨3335, 3399, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_254 :
    b4_10bbba_evBoxOk 6 ⟨3399, 3463, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_255 :
    b4_10bbba_evBoxOk 6 ⟨3463, 3527, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_256 :
    b4_10bbba_evBoxOk 6 ⟨3527, 3591, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_257 :
    b4_10bbba_evBoxOk 6 ⟨3591, 3655, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_258 :
    b4_10bbba_evBoxOk 6 ⟨3655, 3719, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_259 :
    b4_10bbba_evBoxOk 6 ⟨3719, 3783, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_260 :
    b4_10bbba_evBoxOk 6 ⟨3783, 3847, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_261 :
    b4_10bbba_evBoxOk 6 ⟨3847, 3911, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_262 :
    b4_10bbba_evBoxOk 6 ⟨3911, 3975, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_263 :
    b4_10bbba_evBoxOk 6 ⟨3975, 4039, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_264 :
    b4_10bbba_evBoxOk 6 ⟨4039, 4167, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_265 :
    b4_10bbba_evBoxOk 6 ⟨4167, 4295, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_266 :
    b4_10bbba_evBoxOk 6 ⟨4295, 4423, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_267 :
    b4_10bbba_evBoxOk 6 ⟨4423, 4551, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_268 :
    b4_10bbba_evBoxOk 6 ⟨4551, 4679, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_269 :
    b4_10bbba_evBoxOk 6 ⟨4679, 4807, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_270 :
    b4_10bbba_evBoxOk 6 ⟨4807, 4935, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_271 :
    b4_10bbba_evBoxOk 6 ⟨4935, 5063, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_272 :
    b4_10bbba_evBoxOk 6 ⟨5063, 5191, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_273 :
    b4_10bbba_evBoxOk 6 ⟨5191, 5319, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_274 :
    b4_10bbba_evBoxOk 6 ⟨5319, 5447, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_275 :
    b4_10bbba_evBoxOk 6 ⟨5447, 5575, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_276 :
    b4_10bbba_evBoxOk 6 ⟨5575, 5703, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_277 :
    b4_10bbba_evBoxOk 6 ⟨5703, 5831, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_278 :
    b4_10bbba_evBoxOk 6 ⟨5831, 5959, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_279 :
    b4_10bbba_evBoxOk 6 ⟨5959, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      6 48 1
      296 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      6 48 1
      7 1 (b4_10bbba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_59 <|
  hr
private theorem b4_10bbba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      6 48 1
      1285 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      6 48 1
      296 32 (b4_10bbba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_119 <|
  hr
private theorem b4_10bbba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      6 48 1
      1591 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      6 48 1
      1285 128 (b4_10bbba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_179 <|
  hr
private theorem b4_10bbba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      6 48 1
      2631 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      6 48 1
      1591 128 (b4_10bbba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_239 <|
  hr
private theorem b4_10bbba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      6 48 1
      2631 128 b4_10bbba_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_ev6_279 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_10bbba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_m11 b4_10bbba_m12 b4_10bbba_m22
      b4_10bbba_m11Col b4_10bbba_m12Col b4_10bbba_m22Col
      b4_10bbba_hsI b4_10bbba_hσI b4_10bbba_heI
      6 48 1
      7 1 b4_10bbba_ev6_boxes = true :=
  b4_10bbba_ev6_ok_s0 <|
  b4_10bbba_ev6_ok_s1 <|
  b4_10bbba_ev6_ok_s2 <|
  b4_10bbba_ev6_ok_s3 <|
  b4_10bbba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
