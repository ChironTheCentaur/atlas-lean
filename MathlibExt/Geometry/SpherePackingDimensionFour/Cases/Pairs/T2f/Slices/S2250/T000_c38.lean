/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.Tab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCutPath
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_Q
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K63
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K66
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K69
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K71
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K72
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K73
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K74
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K75
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K76
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K77
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K78
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K79
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K80
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K81
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K82
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K83
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K84
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K85
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K86
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K87
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K88
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c38_K89

/-!
# Piece-split canonical chart `c38` (`F = ['0', '0', '1']`, `J = []`) of triple `t000`

Deposit file: `pairs/26-24/slice_2.25-2.275.json`
sha256: `dc559c7aa16cc1bbcd052689da9d8752f635bc0cbb0a3599436d1a9a521052a5`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 15x15x15, 21443 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.CasePairs.T2f.S2250.T000_c38

open PackedBernstein D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2a.FastCutPath D4Packing.CasePairs.T2f.S2250 D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa

theorem hn_153 : check cfg tn_153 xp_153 yp_153 = true :=
  check_fillS sn_153 xp_153 yp_153 hs_153
    (And.intro hn_154 (And.intro (And.intro (And.intro (And.intro (And.intro trivial trivial)
    trivial) (And.intro hn_155 (And.intro (And.intro (And.intro (And.intro (And.intro trivial
    trivial) trivial) (And.intro trivial trivial)) (And.intro hn_156 hn_157)) hn_158))) hn_159)
    hn_160))

theorem hn_145 : check cfg tn_145 xp_145 yp_145 = true :=
  check_fillS sn_145 xp_145 yp_145 hs_145
    (And.intro hn_146 (And.intro (And.intro (And.intro (And.intro trivial trivial) (And.intro
    (And.intro hn_147 (And.intro (And.intro (And.intro (And.intro trivial trivial) trivial)
    trivial) (And.intro (And.intro (And.intro trivial trivial) trivial) (And.intro hn_148
    hn_149)))) hn_150)) hn_151) hn_152))

theorem hn_141 : check cfg tn_141 xp_141 yp_141 = true :=
  check_fillS sn_141 xp_141 yp_141 hs_141
    (And.intro (And.intro hn_142 hn_143) hn_144)

theorem hn_138 : check cfg tn_138 xp_138 yp_138 = true :=
  check_fillS sn_138 xp_138 yp_138 hs_138
    (And.intro hn_139 hn_140)

theorem hn_126 : check cfg tn_126 xp_126 yp_126 = true :=
  check_fillS sn_126 xp_126 yp_126 hs_126
    (And.intro hn_127 (And.intro (And.intro (And.intro (And.intro trivial (And.intro trivial
    trivial)) (And.intro trivial (And.intro trivial trivial))) trivial) (And.intro hn_128
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    (And.intro (And.intro hn_129 hn_130) trivial) (And.intro (And.intro hn_131 hn_132) trivial))
    hn_133) trivial) trivial) trivial) trivial) (And.intro (And.intro trivial (And.intro trivial
    trivial)) (And.intro trivial (And.intro trivial trivial)))) hn_134))))

theorem hn_115 : check cfg tn_115 xp_115 yp_115 = true :=
  check_fillS sn_115 xp_115 yp_115 hs_115
    (And.intro (And.intro (And.intro trivial trivial) (And.intro (And.intro trivial (And.intro
    (And.intro trivial trivial) (And.intro trivial trivial))) trivial)) (And.intro hn_116
    (And.intro hn_117 (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    (And.intro (And.intro (And.intro (And.intro trivial (And.intro trivial trivial)) (And.intro
    hn_118 hn_119)) trivial) hn_120) (And.intro (And.intro (And.intro hn_121 trivial) trivial)
    trivial)) trivial) trivial) trivial) trivial) trivial) hn_122))))

theorem hn_110 : check cfg tn_110 xp_110 yp_110 = true :=
  check_fillS sn_110 xp_110 yp_110 hs_110
    (And.intro hn_111 hn_112)

theorem hn_101 : check cfg tn_101 xp_101 yp_101 = true :=
  check_fillS sn_101 xp_101 yp_101 hs_101
    (And.intro trivial (And.intro (And.intro trivial (And.intro trivial (And.intro trivial
    (And.intro trivial (And.intro trivial trivial))))) (And.intro trivial (And.intro hn_102
    (And.intro (And.intro hn_103 (And.intro (And.intro hn_104 (And.intro hn_105 hn_106))
    (And.intro (And.intro trivial trivial) (And.intro (And.intro hn_107 hn_108) trivial))))
    hn_109)))))

theorem hn_98 : check cfg tn_98 xp_98 yp_98 = true :=
  check_fillS sn_98 xp_98 yp_98 hs_98
    (And.intro (And.intro trivial trivial) (And.intro hn_99 hn_100))

theorem hn_90 : check cfg tn_90 xp_90 yp_90 = true :=
  check_fillS sn_90 xp_90 yp_90 hs_90
    (And.intro trivial (And.intro trivial (And.intro trivial (And.intro (And.intro trivial
    (And.intro trivial (And.intro trivial (And.intro trivial trivial)))) (And.intro hn_91
    (And.intro hn_92 (And.intro (And.intro (And.intro hn_93 hn_94) (And.intro (And.intro trivial
    (And.intro hn_95 hn_96)) trivial)) hn_97)))))))

theorem hn_80 : check cfg tn_80 xp_80 yp_80 = true :=
  check_fillS sn_80 xp_80 yp_80 hs_80
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro hn_81 hn_82) (And.intro
    (And.intro hn_83 hn_84) hn_85)) hn_86) hn_87) hn_88) trivial)

theorem hn_71 : check cfg tn_71 xp_71 yp_71 = true :=
  check_fillS sn_71 xp_71 yp_71 hs_71
    (And.intro (And.intro (And.intro (And.intro hn_72 hn_73) (And.intro (And.intro hn_74 hn_75)
    hn_76)) hn_77) hn_78)

theorem hn_62 : check cfg tn_62 xp_62 yp_62 = true :=
  check_fillS sn_62 xp_62 yp_62 hs_62
    (And.intro (And.intro hn_63 (And.intro hn_64 (And.intro hn_65 hn_66))) (And.intro hn_67
    hn_68))

theorem hn_54 : check cfg tn_54 xp_54 yp_54 = true :=
  check_fillS sn_54 xp_54 yp_54 hs_54
    (And.intro (And.intro hn_55 hn_56) (And.intro (And.intro hn_57 (And.intro hn_58 hn_59))
    hn_60))

theorem hn_51 : check cfg tn_51 xp_51 yp_51 = true :=
  check_fillS sn_51 xp_51 yp_51 hs_51
    (And.intro hn_52 hn_53)

theorem hn_45 : check cfg tn_45 xp_45 yp_45 = true :=
  check_fillS sn_45 xp_45 yp_45 hs_45
    (And.intro (And.intro (And.intro hn_46 (And.intro hn_47 hn_48)) hn_49) (And.intro hn_50
    trivial))

theorem hn_41 : check cfg tn_41 xp_41 yp_41 = true :=
  check_fillS sn_41 xp_41 yp_41 hs_41
    (And.intro hn_42 (And.intro hn_43 hn_44))

theorem hn_35 : check cfg tn_35 xp_35 yp_35 = true :=
  check_fillS sn_35 xp_35 yp_35 hs_35
    (And.intro trivial (And.intro hn_36 (And.intro hn_37 (And.intro hn_38 (And.intro hn_39
    hn_40)))))

theorem hn_29 : check cfg tn_29 xp_29 yp_29 = true :=
  check_fillS sn_29 xp_29 yp_29 hs_29
    (And.intro trivial (And.intro trivial (And.intro hn_30 (And.intro hn_31 (And.intro hn_32
    (And.intro hn_33 hn_34))))))

theorem hn_17 : check cfg tn_17 xp_17 yp_17 = true :=
  check_fillS sn_17 xp_17 yp_17 hs_17
    (And.intro hn_18 (And.intro (And.intro hn_19 (And.intro hn_20 (And.intro hn_21 hn_22)))
    (And.intro (And.intro hn_23 (And.intro hn_24 hn_25)) hn_26)))

theorem hn_8 : check cfg tn_8 xp_8 yp_8 = true :=
  check_fillS sn_8 xp_8 yp_8 hs_8
    (And.intro hn_9 (And.intro (And.intro trivial (And.intro hn_10 (And.intro (And.intro trivial
    (And.intro (And.intro hn_11 (And.intro trivial (And.intro hn_12 hn_13))) hn_14)) (And.intro
    trivial (And.intro (And.intro (And.intro trivial trivial) trivial) trivial))))) hn_15))

theorem hn_1 : check cfg tn_1 xp_1 yp_1 = true :=
  check_fillS sn_1 xp_1 yp_1 hs_1
    (And.intro (And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial
    (And.intro trivial (And.intro trivial (And.intro trivial trivial))))))) (And.intro hn_2
    (And.intro trivial (And.intro (And.intro hn_3 (And.intro trivial (And.intro (And.intro
    (And.intro trivial (And.intro hn_4 (And.intro hn_5 hn_6))) hn_7) (And.intro (And.intro trivial
    trivial) trivial)))) (And.intro (And.intro trivial (And.intro (And.intro trivial trivial)
    (And.intro (And.intro trivial trivial) trivial))) (And.intro trivial trivial))))))

theorem hn_0 : check cfg tn_0 x_tot y_tot = true :=
  check_fillS sn_0 x_tot y_tot hs_0
    (And.intro (And.intro (And.intro (And.intro (And.intro trivial (And.intro trivial (And.intro
    (And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial
    trivial))))) (And.intro hn_1 (And.intro hn_8 (And.intro hn_16 (And.intro (And.intro (And.intro
    (And.intro (And.intro hn_17 hn_27) hn_28) (And.intro (And.intro (And.intro (And.intro
    (And.intro (And.intro (And.intro hn_29 (And.intro hn_35 (And.intro hn_41 hn_45))) (And.intro
    (And.intro hn_51 (And.intro hn_54 hn_61)) (And.intro (And.intro hn_62 hn_69) hn_70)))
    (And.intro hn_71 hn_79)) hn_80) hn_89) trivial) trivial)) trivial) trivial))))))) (And.intro
    (And.intro trivial (And.intro (And.intro trivial (And.intro trivial (And.intro trivial
    (And.intro trivial (And.intro (And.intro trivial (And.intro trivial (And.intro trivial
    trivial))) trivial))))) (And.intro hn_90 hn_98))) (And.intro (And.intro (And.intro trivial
    (And.intro trivial (And.intro trivial (And.intro (And.intro trivial (And.intro trivial
    (And.intro trivial (And.intro trivial trivial)))) trivial)))) (And.intro (And.intro trivial
    (And.intro trivial trivial)) (And.intro hn_101 hn_110))) hn_113))) (And.intro (And.intro
    hn_114 (And.intro (And.intro hn_115 hn_123) hn_124)) hn_125)) (And.intro (And.intro (And.intro
    (And.intro trivial (And.intro hn_126 hn_135)) hn_136) hn_137) hn_138)) (And.intro (And.intro
    hn_141 hn_145) (And.intro hn_153 hn_161)))

theorem hJ : J_ch.card = nfree F_ch := by decide

theorem hc : cfg.Good := by decide

theorem hps :
    ps.map Prod.fst = chartFExPieces Tab.P Tab.fastTab Tab.t000 Tab.L000 F_ch J_ch ++
      kapPieces Tab.P (fun k => D4Packing.CasePairs.T2f.S2250.ubar (![Tab.t000.1, Tab.t000.2.1, Tab.t000.2.2] k)) D4Packing.CasePairs.T2f.S2250.kap Tab.t000 F_ch := by
  rfl

theorem hp : ∀ q ∈ ps,
    bindFExScaled q.2.1 Tab.P 0 q.1 q.2.2.1 q.2.2.2.1 (0 + 16) 158 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp_0
  · exact hp_1
  · exact hp_2
  · exact hp_3
  · exact hp_4
  · exact hp_5
  · exact hp_6

theorem hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hqB_0
  · exact hqB_1
  · exact hqB_2
  · exact hqB_3
  · exact hqB_4
  · exact hqB_5
  · exact hqB_6

theorem c38 :
ChartOK
  ![(D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.1 : ℝ), (D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.2.1 : ℝ),
    (D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.2.2 : ℝ)]
  ![(Tab.bQ Tab.t000.1 Tab.t000.2.1 : ℝ), (Tab.bQ Tab.t000.1 Tab.t000.2.2 : ℝ),
    (Tab.bQ Tab.t000.2.1 Tab.t000.2.2 : ℝ)]
  (triW (Tab.wQ Tab.t000.1 Tab.t000.2.1 : ℝ) (Tab.wQ Tab.t000.2.1 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.2.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.2.1 : ℝ))
  (Tab.L000 : ℝ) (trow D4Packing.CasePairs.T2f.S2250.sys (D4Packing.CasePairs.T2f.S2250.tab.fd.G3 D4Packing.CasePairs.T2f.S2250.sys) (mdK D4Packing.CasePairs.T2f.S2250.tab D4Packing.CasePairs.T2f.S2250.kap) Tab.t000)
  ![some false, some false, some true] ∅ :=
  chartOK_of_FEx_piecesK Tab.fastTab D4Packing.CasePairs.T2f.S2250.tab D4Packing.CasePairs.T2f.S2250.ubar Tab.bQ Tab.wQ D4Packing.CasePairs.T2f.S2250.kap D4Packing.CasePairs.T2f.S2250.sys
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches Tab.t000 Tab.t000_mem Tab.L000
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hkOK hc ps hps hp hqB helev hx hy hGOK hG hbG
    tn_0 hn_0

end D4Packing.CasePairs.T2f.S2250.T000_c38
